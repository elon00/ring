import LeanVerify.Correctness
namespace LeanVerify
def ringInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (ringMint ringInit 2 (2 * ringUnitCostWei)).isSome = true := by decide
example : ringMint { ringInit with locked := 2 } 1 ringUnitCostWei = none := by decide
example : ringAcceptOwner ringInit 0 = none := by decide
end LeanVerify
