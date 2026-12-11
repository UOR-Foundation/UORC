Feature: lift

  The lift applied to the C under fixtures/: every admitted function becomes a
  LexLean definition, held to the compiled original's answers by Lean's kernel.

  @UC-09 @build
  Scenario: Every function of the C under fixtures/ that the lift admits is a LexLean definition over the CInt model that answers, on every sampled input, what the original compiled by clang answered
    Given the definitions python -m uorc model writes into app/src/Lifted.lex.tex
    When prism-code check has Lean's kernel prove every v_ theorem of Lifted
    Then each lifted function answers each sampled input as the compiled original did
    And frontier.toml records every other function with the construct that stops it
