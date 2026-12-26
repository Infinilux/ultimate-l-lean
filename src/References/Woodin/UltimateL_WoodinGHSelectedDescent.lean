import UltimateL_WoodinGHRawCarrier
import UltimateL_WoodinGHRealCover
import UltimateL_WoodinGHLimitCapture

/-! Descend the selected Jensen witness. The existential seed and the
anchored ordinal definition are read on one and the same lower collapse.
No name for the upper seed or for the upper real has to be in range. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {N : Structure.{v}} {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {W : N.Models ZF} {p : GhNameQueryData W} {q : GhNameQueryData Z}
    {e : FullMap N M} (c : GhHcComparison p q e)
include c

set_option maxHeartbeats 950000 in
/-- All lower witnesses are produced from the actual upper presentation
and HC preservation. This does not assert universal Baireness of the
newly selected lower parameter. -/
theorem gh_selected_descent {x : N.Domain} {A S Y F : M.Domain}
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (choice : Rcc_d I q.ω q.R) (xr : N.mem x p.R)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (sub : M.MemberSubset A q.R) (seed : Seed (M := M) A q.R S)
    (sy : M.mem S Y) (ready : GhReadyAt (M := M) S Y sy)
    (law : DefinedOn (M := M) Y (e.map x)) :
    ∃ U G, Wc_map_d p.R p.P U G ∧ N.MemberSubset p.R U ∧ DefinedOn (M := N) U x ∧
      ∃ B T, N.MemberSubset B p.R ∧ Seed (M := N) B p.R T ∧
        ∃ tu : N.mem T U, GhReadyAt (M := N) T U tu := by
  have all : M.MemberSubset q.R Y := by
    obtain ⟨a,pa,tc⟩ := seed
    exact wf.transitive q.R (wf.transitive S sy q.R
      (tc.1 a tc.2.1 q.R ((pa q.R).mpr (.inr rfl))))
  have upper := gh_forward_congr Z wf edge
  have lower := gh_hc_congr_down c wf edge
  obtain ⟨U,G,low⟩ := wc_map_exists_l W (gh_hc_wf_down c (wf.well_founded_l (ZF.modelsKP Z)))
  have reals := gh_lower_all_reals Z c counted idx choice all wf edge low
  obtain ⟨a,ar⟩ := p.hne
  let d : p.raw.Domain := ⟨a,ar⟩
  let d' : q.raw.Domain := ⟨e.map a,real_image Z e.inj e.full W p.real q.real ar⟩
  have test := (gh_collapse_seed_iff Z q wf upper d' all).mpr ⟨A,S,sub,seed,sy,ready⟩
  have down := (hc_name_query_down Z W p q e.map c.omega c.fst c.snd c.elem
    (a := d) (b := d') rfl (ghSomeSeed_m .newest) (ghSomeSeed_m_freeClosed _ rfl)).mpr test
  refine ⟨U,G,low,reals,?_,(gh_collapse_seed_iff W p low lower d reals).mp down⟩
  obtain ⟨T,H,i,tr,h,h',fn,onto,ix,small⟩ :=
    gh_real_chart_parameters Z c counted xr wf.transitive all
  obtain ⟨b,br,bx⟩ := wf.onto (e.map x) law.1
  let b' : q.raw.Domain := ⟨b,br⟩
  have od := (gh_collapse_defined_iff Z q wf upper b' bx).mpr law
  obtain ⟨u,hu,fix⟩ := gh_fixed_real_od_name_down Z c tr h h' fn onto ix idx choice
    small wf edge b' bx od
  obtain ⟨z,_,uz⟩ := low.function.2.1 u.val u.property
  have ux : Rd_entry_d u.val x G := fix U G z low uz ▸ uz
  exact (gh_collapse_defined_iff W p low lower u ux).mp hu

#print axioms gh_selected_descent
end UltimateL.Intro.RankMarker
