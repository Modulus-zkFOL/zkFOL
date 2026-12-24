import Config

# AL keeps its store in the host's cwd; these programs and packages seed a fresh image.
config :al,
  transaction_programs: [:bootstrap, :package_system],
  package_channels: [{:builtin, {:priv, "packages"}}],
  package_environment: [:elixir_process, :mapset, :interval, :constraints]

# AL can serve its shell over MCP, to whoever reaches the port. It is off, so the library opens none.
# Where you want it, `enabled: true, port: 3033` keeps it apart from the GT MCP server at 3030.
config :al, AL.MCP, enabled: false

# Tests keep their own store, apart from a live node's log. They run every field prover, those a
# host has to ask for too.
if config_env() == :test do
  config :zkfol, halo2: true, stwo: true, binius: true
  System.put_env("AL_MNESIA_DISTRIBUTED", "false")
  config :al, mnesia_dir: ".mnesiastore-test/"
end
