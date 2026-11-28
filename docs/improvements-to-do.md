# Improvements to do

- [x] **Prove that applying one builder payment preserves every other balance.** Implemented as `t_7732_withdrawal_balance_frame` (`T-7732-WITHDRAWAL-BALANCE-FRAME`) in `Glamsterdam/Gloas7732/Spec.lean`: proves that applying one covered builder withdrawal debits the paying builder by `w.amount`, credits `w.feeRecipient` by `w.amount`, and leaves every other builder and execution account balance unchanged.

- [ ] **Follow a payment through a shared queue.** When a withdrawal is selected for processing, prove it retains the original bid's builder index, fee recipient and amount, including when another queued bid has the same value. Pair this with the balance theorem above.
- [ ] **Check that successive bids stay backed.** Prove that admitting a second bid accounts for the first obligation, including after it moves from pending payment to pending withdrawal.
- [ ] **Check the weight of a whole attester set.** For one payment entry, prove that the increase equals the sum of effective balances of distinct, newly eligible attesters credited to that entry. Cover overlapping attestations and preservation of other entries.
- [x] **Connect the exit guard to the registry update.** Implemented as `t_7732_exit_registry_frame` (`T-7732-EXIT-REGISTRY-FRAME`) in `Glamsterdam/Gloas7732/Spec.lean`: proves that a rejected exit request leaves the entire registry unchanged and an accepted exit updates only the intended builder's `withdrawableEpoch`.
