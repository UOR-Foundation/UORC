Feature: register

  The refusal register of a real project: which construct, built next, frees
  the most functions. It lifts nothing, keeps no model text and proves nothing.

  @UC-12 @open
  Scenario: The refusal register gives, for each function a C file defines under its own compile command, every cause that stops the lift and none of the file's text, and ranks causes and their families by the functions each alone stops; a direct call is taken as a boundary and translated means only that the translator admitted the body; it is measured against the C under fixtures/ and tests/c and asserts nothing about any other file
    Given the C under fixtures/ and tests/c
    When python -m uorc register runs on each file
    Then tests/test_census.py finds every cause it expects per function, and a direct call counted as a boundary
    And the queue ranks each family of causes by the functions it alone stops
