defmodule Zkfol.ConfigTest do
  use ExUnit.Case

  test "a shell without a name starts no node" do
    System.delete_env("AL_MNESIA_DISTRIBUTED")
    Config.Reader.read!("config/runtime.exs", env: :dev)

    assert System.get_env("AL_MNESIA_DISTRIBUTED") == "false"
  end
end
