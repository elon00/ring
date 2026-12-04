import LeanVerify.Transitions
namespace LeanVerify
def ringSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= ringMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
