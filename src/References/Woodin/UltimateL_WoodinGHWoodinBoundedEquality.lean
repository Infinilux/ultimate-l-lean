import UltimateL_WoodinGHWoodinNameEqualRead
import UltimateL_WoodinGHWoodinNameBoundedSupport

/-! An honest table in a full forcing extension, for bounded pairs of
codes. Its entries are checked on all reals in the outer universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 4800000

theorem gh_woodin_bounded_equality_relation (e : FullMap N M) (onto : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {w S B D T Y : N.Domain} {R L x : M.Domain} (hw : N.IsOmega w)
    (xr : M.mem x R) (filter : GhWideFilter Z (e.map w) (e.map S) (e.map B) L x (e.map Y))
    (tab : GhNameDiffTable Z (e.map w) R (e.map S) (e.map B) L (e.map D) (e.map T))
    (total : ∀ a, M.mem a (e.map D) → ∀ b, M.mem b (e.map D) →
      ∃ q, GhNameDiffTag Z (e.map w) R (e.map S) (e.map B) L (e.map D) a b q)
    (A : N.Domain) (named : ∀ a, N.mem a A → ∃ s, N.mem s D ∧ Nv_value_d Y D s a) :
    ∃ Q : N.Domain, Structure.IsSetRelation I Q ∧ ∀ a b : M.Domain, Rd_entry_d a b (e.map Q) ↔
      M.mem a (e.map A) ∧ M.mem b (e.map A) ∧ GhWideCode Z (e.map w) (e.map S) a ∧
      GhWideCode Z (e.map w) (e.map S) b ∧ ∀ y, M.mem y R →
      (GhWideCodeRead Z (e.map w) (e.map S) a y ↔ GhWideCodeRead Z (e.map w) (e.map S) b y) := by
  obtainₛ Q,rel,rd := ⟪a,b ∈ A | GhWideCode(w,S,a) ∧ GhWideCode(w,S,b) ∧ GhNameEqualHit(Y,D,T,a,b)⟫ using I
  have hw' := image_omega_kp_l e.map e.inj e.full V K hw
  have abs (c : N.Domain) := @gh_wide_code_absolute M N Z V e w S c hw hw' onto
  have hit {a b : N.Domain} (aA : N.mem a A) (bA : N.mem b A) :=
    gh_name_equal_full Z V e xr filter tab total (named a aA) (named b bA)
  have pull := @image_entry_pull_l N M (ZF.modelsKP V) Z.1 e.map e.inj e.full
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  refine ⟨Q,rel.1,fun a b => ⟨?_,?_⟩⟩
  · intro edge
    obtain ⟨u,v,uv,rfl,rfl⟩ := pull edge
    obtain ⟨uA,vA,cu,cv,eq⟩ := (rd u v).mp uv
    exact ⟨e.mem.mpr uA,e.mem.mpr vA,(abs u).mp cu,(abs v).mp cv,(hit uA vA).mp eq⟩
  · rintro ⟨aA,bA,ca,cb,eq⟩
    obtain ⟨u,uA,rfl⟩ := (e.full A a).mp aA
    obtain ⟨v,vA,rfl⟩ := (e.full A b).mp bA
    exact (ent u v Q).mp ((rd u v).mpr ⟨uA,vA,(abs u).mpr ca,(abs v).mpr cb,(hit uA vA).mpr eq⟩)

#print axioms gh_woodin_bounded_equality_relation
end UltimateL.Intro.RankMarker
