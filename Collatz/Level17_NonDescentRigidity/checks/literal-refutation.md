# Literal maximum-profile refutation

The literal finite-profile clause claiming that n=27 attains the maximum first-descent time on 3≤n<4096 is false.

The repaired ordinary-kernel finite component proves `IsFirstDescent 27 59`, `IsFirstDescent 703 81`, and the explicit witness theorem `firstDescent_27_not_unique_maximum`. Since 81>59, 27 is not a maximizer at all. It also proves `IsFirstDescent 1407 81` and classifies k=81 on the full range as implying n=703 or n=1407. The two independent Python implementations agree on these values and on all 4093 census rows.

The distinct true ratio statement is retained separately: 27 has first descent 59 toward 23 and maximizes firstDrop/Nat.size at 59/5. This refutation does not assert the OPEN universal strict ratio claim for every non-descending prefix with n≥3, nor does it assert Collatz convergence or nonexistence of cycles.
