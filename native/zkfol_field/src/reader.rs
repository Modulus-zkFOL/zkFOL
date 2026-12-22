//! A cursor over untrusted bytes.

use crate::Refusal;

/// Every read is checked, and a count is held under what the bytes left could hold before
/// anything is reserved for it, so no input makes a reader allocate more than its own size
/// a small constant times over.
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Reader { bytes, at: 0 }
    }

    /// The refusal of whatever stands here for not being `wanted`.
    pub(crate) fn refuse(&self, wanted: &'static str) -> Refusal {
        Refusal::NotAStatement { at: self.at, wanted }
    }

    /// Everything not read yet.
    pub(crate) fn rest(&self) -> &'a [u8] {
        &self.bytes[self.at..]
    }

    fn take<const N: usize>(&mut self) -> Result<[u8; N], Refusal> {
        let taken = self.rest().first_chunk().ok_or_else(|| self.refuse("more bytes"))?;
        self.at += N;
        Ok(*taken)
    }

    pub(crate) fn expect(&mut self, bytes: &[u8], wanted: &'static str) -> Result<(), Refusal> {
        if !self.rest().starts_with(bytes) {
            return Err(self.refuse(wanted));
        }
        self.at += bytes.len();
        Ok(())
    }

    pub(crate) fn u8(&mut self) -> Result<u8, Refusal> {
        self.take().map(u8::from_be_bytes)
    }

    pub(crate) fn u32(&mut self) -> Result<u32, Refusal> {
        self.take().map(u32::from_be_bytes)
    }

    pub(crate) fn u64(&mut self) -> Result<u64, Refusal> {
        self.take().map(u64::from_be_bytes)
    }

    pub(crate) fn i64(&mut self) -> Result<i64, Refusal> {
        self.take().map(i64::from_be_bytes)
    }

    /// A 32-bit index below `limit`.
    pub(crate) fn index(&mut self, limit: usize, wanted: &'static str) -> Result<usize, Refusal> {
        let refusal = self.refuse(wanted);
        let index = self.u32()? as usize;
        (index < limit).then_some(index).ok_or(refusal)
    }

    /// A counted sequence whose elements take at least `least` bytes each.
    pub(crate) fn list<T>(
        &mut self,
        least: usize,
        mut each: impl FnMut(&mut Self) -> Result<T, Refusal>,
    ) -> Result<Vec<T>, Refusal> {
        let refusal = self.refuse("a count the bytes can hold");
        let count = self.u32()? as usize;
        if count.checked_mul(least).is_none_or(|size| size > self.rest().len()) {
            return Err(refusal);
        }
        (0..count).map(|_| each(self)).collect()
    }
}
