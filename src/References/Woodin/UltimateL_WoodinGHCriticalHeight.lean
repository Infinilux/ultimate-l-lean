import UltimateL_WoodinGHCriticalTest
import UltimateL_WoodinGHCriticalTransport

/-! Images of the critical ordinal are the first uncountable ordinals computed by the targets. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

include rc in
theorem gh_critical_restrict (ec : M.mem e C) (kc : M.mem κ C) (wc : M.mem w C)
    (inj : M.IsSetInjectionFromTo J e δ w) (sub : M.MemberSubset κ δ) :
    ∃ g, M.mem g C ∧ M.IsSetInjectionFromTo J g κ w := by
  obtain ⟨X,xc,prod⟩ := gh_club_product Z rc kc wc
  obtain ⟨Y,yc,rem⟩ := rc.exists_l K .diff ec xc ec
  obtain ⟨g,gc,law⟩ := rc.exists_l K .diff ec yc ec
  have read p : M.mem p g ↔ M.mem p e ∧ M.mem p X := by
    refine (law p).trans ⟨fun ⟨pe,no⟩ => ⟨pe,?_⟩,fun ⟨pe,px⟩ => ⟨pe,?_⟩⟩
    · exact Classical.byContradiction fun bad => no ((rem p).mpr ⟨pe,bad⟩)
    exact fun py => ((rem p).mp py).2 px
  have old {i j} (ij : Rd_entry_d i j g) : Rd_entry_d i j e := by
    obtain ⟨p,pij,pg⟩ := ij
    exact ⟨p,pij,((read p).mp pg).1⟩
  refine ⟨g,gc,fn0_function_l K ⟨fun p pg => (prod p).mp ((read p).mp pg).2,?_,
    fun i _ j _ k _ ij ik => inj.1.1.2 i j k (old ij) (old ik)⟩,
    fun i j n a b => inj.2 i j n (old a) (old b)⟩
  intro i ik
  obtain ⟨j,jw,p,pij,pe⟩ := inj.1.2.2 i (sub i ik)
  exact ⟨j,jw,p,pij,(read p).mpr ⟨pe,(prod p).mpr ⟨i,ik,j,jw,pij⟩⟩⟩

include rc in
theorem gh_critical_above (first : GhCriticalFirst Z C w κ) (wc : M.mem w C)
    (ord : M.IsOrdinal δ) (ec : M.mem e C) (inj : M.IsSetInjectionFromTo J e δ w) : M.mem δ κ := by
  rcases KP.ordinal_trichotomy_l K ord first.2.1 with rfl|lt|gt
  · exact (first.2.2.1 e ec inj).elim
  · exact lt
  obtain ⟨g,gc,gi⟩ := gh_critical_restrict Z rc ec first.1 wc inj (ord.transitive κ gt)
  exact (first.2.2.1 g gc gi).elim

include hw in
theorem gh_critical_counted_injection (dh : Kh_counted_d w δ) :
    ∃ e, Kh_counted_d w e ∧ M.IsSetInjectionFromTo J e δ w := by
  obtain ⟨C,tc,small,dc',wc⟩ := gh_hull_support Z hw dh (gh_counted_omega_reals Z hw).1
  obtain ⟨e,inj⟩ := gh_thin_small Z hw dh
  exact ⟨e,gh_echo_graph Z hw tc small (tc δ dc') (inj.1.mono_target_l J (tc w wc)),inj⟩

include hw in
theorem gh_critical_hartogs (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (first : GhCriticalFirst Z T w κ) (hart : M.IsHartogsNumber J γ w) : κ = γ := by
  rcases KP.ordinal_trichotomy_l K first.2.1 hart.1 with eq|kg|gk
  · exact eq
  · have kh := gh_counted_subset Z hw first.2.1.transitive ((hart.2 κ first.2.1).mp kg)
      (show M.MemberSubset κ κ from fun _ => id)
    obtain ⟨e,eh,inj⟩ := gh_critical_counted_injection Z hw kh
    exact (first.2.2.1 e (inside e eh) inj).elim
  obtain ⟨e,_,inj⟩ := first.2.2.2 γ gk
  exact (KP.mem_irrefl_d K γ ((hart.2 γ hart.1).mpr ⟨e,inj⟩)).elim

#print axioms gh_critical_restrict
#print axioms gh_critical_above
#print axioms gh_critical_counted_injection
#print axioms gh_critical_hartogs
end UltimateL.Intro.RankMarker
