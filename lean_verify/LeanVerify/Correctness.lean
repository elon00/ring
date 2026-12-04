import LeanVerify.Security
namespace LeanVerify
theorem ring_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : ringMint st amt val = some st') :
    st'.totalSupply <= ringMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold ringMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem ring_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : ringMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold ringMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
