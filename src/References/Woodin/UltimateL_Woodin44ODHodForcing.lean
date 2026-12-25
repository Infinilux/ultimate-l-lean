import UltimateL_Woodin44ODSharedGeneric
import UltimateL_Woodin44ODDigitNames
import YesMetaZFC.Model.Forcing.Order.ProductRight

/-! Exact Vopěnka ground forcing as a literal member of HOD[p].
The set p need not itself be a real or an ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjOrderGraph / ghCjOrderGraph_m (p I₀ S) in M using Z, Z.1, J :=
  ⟪∀ k, k ∈ S ↔ ∃ i ∈ I₀, ∃ j ∈ I₀, kpair0_sat_l(k,i,j) ∧ GhCjStronger(p,i,j)⟫

include Z
theorem gh_cj_hod_source_order {p X I₀ : M.Domain} (hi : Hb_d p I₀)
    (codes : GhCjCodePool Z p X I₀) :
    ∃ S, Hb_d p S ∧ (∀ i j, Entry_d M i j S ↔ M.mem i I₀ ∧ M.mem j I₀ ∧
      GhCjStronger Z p i j) ∧ Cond_order_d M I₀ S I₀ := by
  obtain ⟨U,uu⟩ := ZF.exists_cartesianProduct Z J I₀ I₀
  obtainₛ S,sr := ⟪k ∈ U | ∃ i ∈ I₀, ∃ j ∈ I₀, kpair0_sat_l(k,i,j) ∧ GhCjStronger(p,i,j)⟫ using J
  have shape : GhCjOrderGraph Z p I₀ S := by
    intro k
    refine (sr k).trans ⟨And.right,?_⟩
    rintro ⟨i,ii,j,ji,pair,h⟩
    exact ⟨(uu k).mpr ⟨i,ii,j,ji,pair⟩,i,ii,j,ji,pair,h⟩
  have od : Ob_d p S := by
    let φ : UnarySchema 2 := ⟨closedₛ ghCjOrderGraph_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [p,I₀].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p)
      (Fin.cases (oa_bracket_l.mp (ha_oa_l hi)) (fun i => i.elim0)))
    intro V
    have sat : φ.denote ρ V ↔ GhCjOrderGraph Z p I₀ V := by
      simp only [φ,schema_eval,ghCjOrderGraph_sat_l Z]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members V S fun k => (h k).trans (shape k).symm,
      fun e => e.symm ▸ shape⟩
  have hh : Hb_d p S := ha_of_members_l Z (oa_bracket_l.mpr od) (by
    intro k ks
    obtain ⟨i,ii,j,ji,pair,_⟩ := (shape k).mp ks
    exact ha_kpair_l Z (ha_trans_l hi ii) (ha_trans_l hi ji) pair)
  have edge (i j) : Entry_d M i j S ↔ M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j := by
    constructor
    · rintro ⟨k,pair,ks⟩
      obtain ⟨i',ii,j',ji,pair',s⟩ := (shape k).mp ks
      obtain ⟨rfl,rfl⟩ := J.injective pair pair'
      exact ⟨ii,ji,s⟩
    · rintro ⟨ii,ji,h⟩
      obtain ⟨k,pair⟩ := J.total i j
      exact ⟨k,pair,(shape k).mpr ⟨i,ii,j,ji,pair,h⟩⟩
  obtain ⟨T,t,O⟩ := gh_cj_code_order Z codes
  have same (i j) := (t i j).trans (edge i j).symm
  exact ⟨S,hh,edge,fun i ii => (same i i).mp (O.refl i ii),
    fun a b c ai bi ci ab bc => (same a c).mp (O.trans a b c ai bi ci ((same a b).mpr ab) ((same b c).mpr bc)),
    fun a ai u => O.zero a ai ((same a I₀).mpr u)⟩

/-- The actual ground predicate lies in HOD[p], as do all old
ordinals.  The ordinal-valued packet itself is available for checks. -/
theorem gh_cj_packet_ground {p : M.Domain} (op : ∀ i, M.mem i p → M.IsOrdinal i) :
    Hb_d p p ∧ ∀ a, M.IsOrdinal a → Hb_d p a :=
  ⟨ha_of_members_l Z (oa_bracket_l.mpr (ob_parameter_l Z p))
    (fun i ip => ha_ordinal_l Z false p (op i ip)),fun _ ha => ha_ordinal_l Z false p ha⟩

/-- The universe of the actual forcing construction is (local HOD[p]),
not an external arithmetic model. Both its product forcing and the
ground coordinate poset are proved to have the actual indicated order. -/
theorem gh_cj_hod_product_forcing {p X I₀ : M.Domain} (hi : Hb_d p I₀)
    (codes : GhCjCodePool Z p X I₀) :
    let H := hb_model_l Z p
    let W := ZFC.models_zf_l (hb_model_zfc_l Z p)
    let I : H.Domain := ⟨I₀,hi⟩
    ∃ S J₂ S₂ : H.Domain,
      (∀ i j, Entry_d M i j S.val ↔ M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j) ∧
      Cond_order_d H I S I ∧ Prod_d W I S I S J₂ S₂ ∧ Cond_order_d H J₂ S₂ J₂ := by
  let H := hb_model_l Z p
  let W := ZFC.models_zf_l (hb_model_zfc_l Z p)
  let I : H.Domain := ⟨I₀,hi⟩
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
    ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,m,eq⟩ => eq ▸ m⟩⟩
  obtain ⟨S,hs,entry,O⟩ := gh_cj_hod_source_order Z hi codes
  let S' : H.Domain := ⟨S,hs⟩
  have abs (a b : H.Domain) : Entry_d H a b S' ↔ Entry_d M a.val b.val S :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b S'
  have ground : Cond_order_d H I S' I :=
    ⟨fun a ai => (abs a a).mpr (O.refl a.val ai),
      fun a b c ia ib ic ab bc => (abs a c).mpr (O.trans a.val b.val c.val ia ib ic
        ((abs a b).mp ab) ((abs b c).mp bc)),
      fun a ai h => Subtype.ext (O.zero a.val ai ((abs a I).mp h))⟩
  obtain ⟨J₂,S₂,pr,ord⟩ := product_order_l W ground ground
  exact ⟨S',J₂,S₂,entry,ground,pr,ord⟩

#print axioms gh_cj_hod_product_forcing
end UltimateL.Intro.RankMarker


