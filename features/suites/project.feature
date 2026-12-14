Feature: project

  The C under a folder as one LexLean project, as uorust project does for a
  Cargo workspace, and a check that the project is current.

  @UC-14 @open
  Scenario: uorc project writes every C file under a folder as one LexLean project over the shared model of memory, with a frontier that lists each function as lifted or refused with its first cause and each file that did not compile, and uorc project --check says whether a folder is the current projection of its source; on the C under tests/c the projection passes lexlean check and a changed source is reported stale; lifted means a definition was written, not that its calls agree
    Given the C under tests/c
    When python -m uorc project runs on it
    Then frontier.toml lists every function as lifted or refused with its cause
    And lexlean check accepts the project after lexlean lock
    And python -m uorc project --check reports a changed source as stale
