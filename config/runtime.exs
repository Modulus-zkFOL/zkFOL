import Config

# AL can start a node, for shells that share its store, and a node opens two ports to the
# network. It is off, so a shell without a name opens none.
if config_env() != :test do
  System.put_env("AL_MNESIA_DISTRIBUTED", "false")
  config :al, mnesia_dir: System.get_env("AL_MNESIA_DIR") || ".mnesiastore-#{node()}/"
end
