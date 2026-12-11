Feature: routes

  UORC's route table: each kind of C fact to the one Prism record and
  facet it becomes, and every request it refuses, with the exact refusal.

  @UC-01 @build
  Scenario: UORC's application answers every C fact kind of model/routes.toml with its route, its Prism record and its facet
    Given the model in app/src/Routes.lex.tex, written from model/routes.toml
    When prism-code check has Lean's kernel prove Routes.answers_vector_1
    Then the request function-body is answered route UC-R14, fact function-body, record LexLean.definition, facet behavior
    And prism-code build replays every fact kind's own request

  @UC-02 @build
  Scenario: The route table is total and unambiguous: every fact kind routes to its own row, every row's index is its position, and any two kinds naming different routes are refused as ambiguous, over the whole table
    Given the 30 routes of model/routes.toml
    When prism-code check has Lean's kernel prove Routes.every_pair_of_routes_is_refused_as_ambiguous
    Then no fact kind is routed to another row, and no two kinds of different routes are admitted together

  @UC-03 @build @rejects
  Scenario: An empty request is refused
    Given the empty request
    When prism-code check has Lean's kernel prove Routes.answers_vector_4
    Then the answer is error empty

  @UC-04 @build @rejects
  Scenario: A request with a blank line is refused
    Given the request function-body followed by a line feed
    When prism-code check has Lean's kernel prove Routes.answers_vector_5
    Then the answer is error blank-fact

  @UC-05 @build @rejects
  Scenario: A tag no route names is refused and echoed, wherever it stands in the request
    Given the request goroutine, alone and after translation-unit
    When prism-code check has Lean's kernel prove Routes.answers_vector_7
    Then the answer is refused unknown-fact, then fact goroutine

  @UC-06 @build @rejects
  Scenario: Two known tags naming different routes are refused as ambiguous, naming both
    Given the request memory-use then global-state
    When prism-code check has Lean's kernel prove Routes.answers_vector_8
    Then the answer is refused ambiguous, then fact memory-use, then fact global-state

  @UC-07 @build @rejects
  Scenario: A request that is not well-formed UTF-8 is refused
    Given the one-byte request 0xff
    When prism-code check has Lean's kernel prove Routes.answers_vector_9
    Then the answer is error invalid-utf8

  @UC-08 @build @rejects
  Scenario: A request longer than the request naming every fact kind once is refused
    Given a request of 640 bytes, past the derived limit of 402
    When prism-code check has Lean's kernel prove Routes.answers_vector_10
    Then the answer is error too-large
