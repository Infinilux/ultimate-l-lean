import UBScaleOrdinalProjection
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {N : Structure.{u}} (W : N.Models ZF) (e : CheckedMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
include Z W in
theorem inverse_edges_image {D L : M.Domain}
    (inv : ∀ y x, Rd_entry_d y x L → Rd_entry_d x y D) :
    ∀ y x, Rd_entry_d y x (e.map L) → Rd_entry_d x y (e.map D) := by
  intro y x yx
  obtain ⟨y₀,x₀,yx₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full yx
  exact (checked_rd_iff Z W e x₀ y₀ D).mp (inv y₀ x₀ yx₀)
include Z W in
theorem coordinate_keep_image {w A X D : M.Domain}
    (prod : M.IsCartesianProduct I X w A)
    (_fd : M.IsSetFunction I D) (bound : ∀ u v, Rd_entry_d u v D → M.mem u X)
    (keep : ∀ u v, Rd_entry_d u v D → ∀ i a, KPair_d M u i a → ∃ b, KPair_d M v i b) :
    ∀ u v, Rd_entry_d u v (e.map D) → ∀ i a, KPair_d N u i a → ∃ b, KPair_d N v i b := by
  intro u v uv i a pair
  obtain ⟨u₀,v₀,uv₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full uv
  obtain ⟨i₀,_,a₀,_,p₀⟩ := (prod u₀).mp (bound u₀ v₀ uv₀)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l N pair (image_kpair_l e.map e.full p₀)
  obtain ⟨b,bp⟩ := keep u₀ v₀ uv₀ i₀ a₀ p₀
  exact ⟨e.map b,image_kpair_l e.map e.full bp⟩
include Z in
theorem recode_with_cardinal_surjection {w Λ H X Y F G T f : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (prodX : M.IsCartesianProduct I X w Λ) (prodY : M.IsCartesianProduct I Y w H)
    (fs : Fseq_space_d I w X F) (gs : Fseq_space_d I w Y G) (tree : Tree_d G T)
    (ff : M.IsSetFunctionFromTo I f Λ H) (onto : M.IsSetSurjectiveOnto I f Λ H) :
    ∃ S, Tree_d F S ∧
      (∀ x, Tp_projection_d I w w X F S x ↔ Tp_projection_d I w w Y G T x) ∧
      ∀ (N : Structure.{u}) (W : N.Models ZF) (e : CheckedMap M N) (_hw' : N.IsOmega (e.map w)),
        ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map X) (e.map F) (e.map S) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map w) (e.map Y) (e.map G) (e.map T) x := by
  obtain ⟨g,gi,inv⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I oΛ ff onto
  obtain ⟨D,cm⟩ := coordinate_map_exists Z prodX prodY ff
  obtain ⟨L,lm⟩ := coordinate_map_exists Z prodY prodX gi.1
  have inverse := coordinate_right_inverse Z cm lm prodX inv
  have keep (u v : M.Domain) (uv : Rd_entry_d u v D) (i a : M.Domain) (pa : KPair_d M u i a) : ∃ b, KPair_d M v i b := coordinate_keep Z cm uv pa
  obtain ⟨S,pull⟩ := tr_pull_exists_l I Z D F T
  refine ⟨S,pull.tree_l I Z cm.1 fs gs tree,
    projection_pull_equiv Z hw prodX fs gs cm.1 lm.1 inverse keep pull,?_⟩
  intro N W e hw' x
  have prodE := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prodX
  have df := checked_function Z W e cm.1
  have lf := checked_function Z W e lm.1
  exact projection_pull_equiv W hw' prodE (image_fseq_l Z W e.map e.inj e.full hw hw' fs)
    (image_fseq_l Z W e.map e.inj e.full hw hw' gs) df lf
    (inverse_edges_image Z W e inverse)
    (coordinate_keep_image Z W e prodX cm.1.1 (fun u v uv=>cm.1.input_mem_of_pairMember uv) keep)
    (image_tree_pullback_l Z W e.map e.inj e.full cm.1 fs pull) x
#print axioms recode_with_cardinal_surjection
end UltimateL.HODSeat.UBScaleSource
