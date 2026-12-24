import UltimateL_WoodinGHLarsonOmegaTwoAtlas
import UltimateL_WoodinGHLarsonAtlasProjection
import UltimateL_WoodinGHLarsonRestrictedAddresses

/-! Compute the wide quotient on the full degree set, restrict it
without changing its ordinal, and form the exact narrow atlas on the
measure-one arithmetic domain. The only smallness assumption is on the
actual second-cardinal-successor quotient, not on an abstract bound for
unconstructed local charts. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonOmegaTwoProduct
    (w S R D U κ z W V H δ q : M.Domain) : Prop where
  hartogs : M.IsHartogsNumber J κ w
  zero : ∀ x, ¬ M.mem x z
  bounds : GhVarAddressBound (M:=M) D W V κ z
  values : ∀ d a, Rd_entry_d d a V ↔ M.mem d D ∧
    GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d a
  small : ∀ d a, Rd_entry_d d a V → M.IsOrdinal a ∧ M.mem a κ
  family : ∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f
  ordinal : GhVarOrdinalAddress Z D U κ H δ q

theorem gh_larson_actual_omega_two_product
    {w S R D U ξ : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (degrees : GhSDegrees S R D)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U) :
    ∃ κ z W V H δ q, GhLarsonOmegaTwoProduct Z w S R D U κ z W V H δ q := by
  obtain ⟨W,V,vf,v⟩ := gh_larson_collect_omega_two Z real.1 degrees
  obtain ⟨κ,hk⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  have wk := (hk.2 w (real.1.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ t => t))
  have inspect d a (row : Rd_entry_d d a V) :
      M.IsOrdinal a ∧ M.CardinalLessOrEqual J a w ∧ M.mem w a := by
    obtain ⟨dd,val⟩ := (v d a).mp row
    obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
    obtain ⟨A,seed⟩ := seed_exists Z S x
    exact gh_larson_omega_two_degree_countable Z real ad dc oξ sξ xr dx seed val
  have b : GhVarAddressBound (M:=M) D W V κ z :=
    ⟨vf,hk.1.transitive _ wk _ zw,fun d a row => by
      obtain ⟨oa,le,_⟩ := inspect d a row
      exact hk.1.transitive.memberSubset ((hk.2 a oa).mpr le),
      fun d a row => by
        obtain ⟨oa,_,wa⟩ := inspect d a row
        exact oa.transitive _ wa _ zw⟩
  obtain ⟨_,H,δ,_,q,_,fam,_,ord,_⟩ := gh_var_address_quotients Z real.1 dc cc ultra hk.1 b
  exact ⟨κ,z,W,V,H,δ,q,hk,hz,b,v,fun d a da => by
    obtain ⟨oa,le,_⟩ := inspect d a da
    exact ⟨oa,(hk.2 a oa).mpr le⟩,fam,ord⟩

set_option maxHeartbeats 3000000 in
theorem gh_larson_projection_of_actual_low_product
    {w S R D U E θ A₀ ξ ν Words T H L F r κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (base : Seed (M:=M) S S A₀)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (arith : ∃ G, M.mem G U ∧ ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d)
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) : GhOrdinaryProjection Z w θ E := by
  obtain ⟨G,gu,good⟩ := arith
  obtain ⟨_,_,_,_,_,_,_,AV,PL,QL,BL,TL,EL,Vgood,chart⟩ :=
    gh_larson_actual_degree_atlas Z real degrees good base oξ sξ source fields
  obtain ⟨U',V',H',q',trace,ultra',cc',vr,wideBounds,fam',wide',_⟩ :=
    gh_var_addresses_on_large Z real.1 ultra cc gu product.bounds product.family product.ordinal
  have one d a (row : Rd_entry_d d a Vgood) : Rd_entry_d d a V' := by
    obtain ⟨dg,v⟩ := (chart.wide d a).mp row
    have dd := (good d dg).1
    obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
    obtain ⟨A,seed⟩ := seed_exists Z S x
    exact (vr.2 d a).mpr ⟨dg,(product.values d a).mpr ⟨dd,
      gh_larson_good_omega_two_is_omega_two Z real.1 xr dx seed v⟩⟩
  have data d A (da : Rd_entry_d d A AV) :
      ∃ a, Rd_entry_d d a V' ∧ M.IsOrdinal A ∧ M.MemberSubset A a ∧ (∃ x, M.mem x A) := by
    obtain ⟨a,_,dw⟩ := chart.wf.2.1 d (chart.av.bound_l da).1
    exact ⟨a,one d a dw,chart.narrow Z da dw⟩
  have bounds : GhVarAddressBound (M:=M) G _ AV κ z :=
    ⟨chart.av,wideBounds.zeroBound,fun d A da => by
      obtain ⟨a,da',_,sub,_⟩ := data d A da
      exact fun x xa => wideBounds.bound d a da' x (sub x xa),
      fun d A da => by
        obtain ⟨_,_,ord,_,nz⟩ := data d A da
        exact ord.empty_mem_of_nonempty K nz product.zero⟩
  have countable d (_ : M.mem d G) A (da : Rd_entry_d d A AV) :
      ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A := by
    have ord := chart.ords Z da
    obtain ⟨a,da',_,sub,nz⟩ := data d A da
    obtain ⟨oa,ak⟩ := product.small d a ((vr.2 d a).mp da').2
    have Aκ : M.mem A κ := by
      rcases KP.ordinal_trichotomy_l K ord oa with rfl | lt | gt
      · exact ak
      · exact product.hartogs.1.transitive _ ak _ lt
      · exact (KP.mem_irrefl_d K a (sub a gt)).elim
    exact gh_larson_countable_nonempty_onto Z nz ((product.hartogs.2 A ord).mp Aκ)
  refine gh_larson_numbered_family_projection Z real dc ultra' cc' product.hartogs.1 bounds
    (fun _ _ da => chart.ords Z da) chart.pf chart.qf chart.bf chart.tf
    ((trace G).mpr ⟨gu,fun _ h => h⟩) countable
    (fun _ _ _ _ _ _ _ da dp dq db dt => chart.localRows Z da dp dq db dt)
    (fun x xf xe => chart.points Z mu ultra.1.base_l gu trace bounds.bound
      ((real.2 x).mpr (fn0_function_l K xf)) xe)
    wideBounds.functions (fun _ h => h) ?_ fam' wide' inf low det ne
  intro d _ A a da dw
  obtain ⟨a',dw',_,sub,_⟩ := data d A da
  exact ((fn0_function_l K wideBounds.functions).1.2 d a' a dw' dw) ▸ sub

#print axioms gh_larson_actual_omega_two_product
#print axioms gh_larson_projection_of_actual_low_product
end UltimateL.Intro.RankMarker
