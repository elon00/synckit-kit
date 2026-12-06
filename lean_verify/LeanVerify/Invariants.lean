import LeanVerify.Transitions
namespace LeanVerify
def synckit_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= synckit_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
