import UltimateL_WoodinHCAnchorOD
import UltimateL_WoodinRemark44CountableBasis

/-! Each real has a countable transitive closure with an HC enumeration.
The enumeration can be used as an actual parameter in the anchored query. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 700000 in
theorem gh_real_tc_enumeration {ω R x : M.Domain}
    (real : Baire_d I ω R) (xr : M.mem x R) :
    ∃ T H, Tc_d (M := M) x T ∧ M.IsSetFunctionFromTo I H ω T ∧
      M.IsSetSurjectiveOnto I H ω T ∧ Kh_counted_d ω H := by
  let k := ZF.modelsKP Z
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z x
  obtain ⟨id,idF,_⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨C,trC,small,wC,pairs⟩ := countable_pair_enclosure Z real.1
    (real.1.transitive k) ⟨id,idF⟩
  have sub : M.MemberSubset x C := by
    intro p px
    have f := (real.2 x).mp xr
    obtain ⟨a,b,ab⟩ := f.1.1 p px
    have e : M.PairMember I a b x := ⟨p,ab,px⟩
    exact pairs p a b (f.input_mem_of_pairMember e) (f.output_mem_of_pairMember e) ab
  obtain ⟨D,trD,sc,cd,xd⟩ := countable_transitive_insert Z real.1 trC small sub
  have td := tc.2.2 D trD xd
  obtain ⟨g,inj⟩ := sc
  obtainₛ (point) H,fn,read := ⟪i ∈ ω ↦ y ∈ T |
    (y ∈ T ∧ rd_entry0_sat_l(y,i,g)) ∨
      (y = x ∧ ¬ (∃ z ∈ T, rd_entry0_sat_l(z,i,g)))⟫ using I
  case value =>
    intro i _
    by_cases found : ∃ z, M.mem z T ∧ Rd_entry_d z i g
    · obtain ⟨z,zt,zi⟩ := found
      refine ⟨z,zt,.inl ⟨zt,zi⟩,?_⟩
      rintro y (⟨_,yi⟩|⟨_,no⟩)
      · exact inj.2 z y i zi yi
      · exact (no ⟨z,zt,zi⟩).elim
    · refine ⟨x,tc.2.1,.inr ⟨rfl,found⟩,?_⟩
      rintro y (⟨yt,yi⟩|⟨eq,_⟩)
      · exact (found ⟨y,yt,yi⟩).elim
      · exact eq.symm
  have onto : M.IsSetSurjectiveOnto I H ω T := by
    intro y yt
    obtain ⟨i,iw,yi⟩ := inj.1.2.2 y (td y yt)
    exact ⟨i,iw,(read i y).mpr ⟨iw,.inl ⟨yt,yi⟩⟩⟩
  obtain ⟨U,trU,uc,_,pairU⟩ := countable_pair_enclosure Z real.1 trD ⟨g,inj⟩
  have hu : M.MemberSubset H U := by
    intro p ph
    obtain ⟨a,b,ab⟩ := fn.1.1 p ph
    have e : M.PairMember I a b H := ⟨p,ab,ph⟩
    exact pairU p a b (cd a (wC a (fn.input_mem_of_pairMember e)))
      (td b (fn.output_mem_of_pairMember e)) ab
  obtain ⟨V,trV,⟨j,jf,ji⟩,_,hv⟩ := countable_transitive_insert Z real.1 trU uc hu
  exact ⟨T,H,tc,fn,onto,V,j,trV,hv,fn0_of_function_l k jf,fun a _ b _ i _ => ji a b i⟩

section Down
variable {N : Structure.{v}} {W : N.Models ZF}
variable {p : GhNameQueryData W} {q : GhNameQueryData Z} {e : FullMap N M}
    (c : GhHcComparison p q e)
include c

theorem gh_hc_parameter_up {a : N.Domain} (ha : p.HC a) : q.HC (e.map a) := by
  have h := (c.elem (.existsE (.equal 0 1) : Kh_form_m 1) (fun _ => a) (fun _ => ha)).mp
    ⟨a,ha,rfl⟩
  change ∃ b, q.HC b ∧ b = e.map a at h
  obtain ⟨_,hb,rfl⟩ := h
  exact hb

theorem gh_real_chart_parameters {x : N.Domain} {Y : M.Domain}
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a) (xr : N.mem x p.R)
    (tr : M.TransitiveSet Y) (all : M.MemberSubset q.R Y) :
    ∃ T H i, N.TransitiveSet T ∧ p.HC H ∧ q.HC (e.map H) ∧
      N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) H p.ω T ∧
      N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) H p.ω T ∧
      Rd_entry_d i x H ∧ M.MemberSubset (e.map T) Y := by
  obtain ⟨T,H,tc,fn,onto,hc⟩ := gh_real_tc_enumeration W p.real xr
  obtain ⟨i,_,ix⟩ := onto x tc.2.1
  have tc' := Tc_d.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) e.map e.inj e.full tc
  have xY := all _ (real_image Z e.inj e.full W p.real q.real xr)
  exact ⟨T,H,i,tc.1,counted _ hc,gh_hc_parameter_up Z c (counted _ hc),fn,onto,ix,
    tc'.2.2 Y tr xY⟩

/-- No shared enumeration of the entire real space, or name for any
particular real, is needed to cover the reals in the lower collapse. -/
theorem gh_lower_all_reals {Y F : M.Domain} {U G : N.Domain}
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (choice : Rcc_d I q.ω q.R) (all : M.MemberSubset q.R Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (low : Wc_map_d p.R p.P U G) : N.MemberSubset p.R U := by
  intro x xr
  obtain ⟨T,H,i,tr,h,h',fn,onto,ix,sub⟩ :=
    gh_real_chart_parameters Z c counted xr wf.transitive all
  obtain ⟨C,chart⟩ := hc_anchor_countable_chart_down Z c h h' fn onto tr idx choice sub wf edge
  obtain ⟨a,ar,ia⟩ := chart.names.2.2 i (fn.input_mem_of_pairMember ix)
  obtain ⟨y,yu,ay⟩ := low.function.2.1 a ar
  have eq := gh_counted_chart_fixed W tr chart low (gh_hc_congr_down c wf edge) ix ia ay
  exact eq ▸ yu

end Down
#print axioms gh_real_tc_enumeration
#print axioms gh_lower_all_reals
end UltimateL.Intro.RankMarker
