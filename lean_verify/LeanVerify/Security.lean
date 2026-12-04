import LeanVerify.Invariants
namespace LeanVerify
theorem ring_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : ringMint st amt val = none := by
  simp [ringMint, hLock]

theorem ring_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * ringUnitCostWei) : ringMint st amt val = none := by
  unfold ringMint
  simp [Nat.not_le_of_lt hUnder]

theorem ring_zero_owner_rejected (st : ContractState) :
    ringAcceptOwner st 0 = none := by
  simp [ringAcceptOwner]
end LeanVerify
