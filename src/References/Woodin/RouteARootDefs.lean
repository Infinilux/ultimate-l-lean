import RouteARudImage
import RouteATapeUp
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
def GhRelativeAssignments (U w X E : M.Domain) : Prop :=
  M.mem E U ∧ ∀ h, M.mem h U → (M.mem h E ↔ M.IsSetFunctionFromTo J h w X)

def GhFixedLocal (U w X e a s x E : M.Domain) : Prop :=
  ∃ c R n f g m F k H Y,
    M.mem c U ∧ M.mem R U ∧ M.mem n U ∧ M.mem f U ∧ M.mem g U ∧
    M.mem m U ∧ M.mem F U ∧ M.mem k U ∧ M.mem H U ∧ M.mem Y U ∧
    Smem_d J c X R ∧ M.mem x X ∧ M.mem n w ∧ M.IsSetFunctionFromTo J s n X ∧
    Senv_fill_d J w e n s f ∧ Senv_update_d J f e x g ∧ Sformula_d J w a m F k ∧
    Seval_d J X R E F m H ∧ Rd_entry_d k Y H ∧ M.mem g Y

def GhLocalTape (T w X e a s x : M.Domain) : Prop :=
  ∃ E, GhRelativeAssignments Z T w X E ∧ GhFixedLocal Z T w X e a s x E ∧
    ∀ y, M.mem y T → GhFixedLocal Z T w X e a s y E → y = x

def GhRootTape (T w q x : M.Domain) : Prop :=
  ∃ α z p t X e a s, M.mem w T ∧ M.mem x T ∧ M.mem X T ∧ M.mem e T ∧ M.mem a T ∧ M.mem s T ∧
    GhPairCert J T α z t ∧ GhPairCert J T t p q ∧ Vr_d T α X ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem e X ∧ GhSyntaxTape Z T w a z ∧ GhSeqTape Z T w s p ∧
    GhLocalTape Z T w X e a s x

end UltimateL.RouteAOriginal.RankMarker
