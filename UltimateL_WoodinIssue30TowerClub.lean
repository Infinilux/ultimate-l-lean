import UltimateL_WoodinIssue30SteelTests

/-!
# Issue 30: the actual stationary-tower contradiction

The two assumptions here are precisely the small two-step point
test and the stationary-tower point test. Neither is a club, tree,
or local correctness assumption. Once a tower filter is available,
even external countability is unnecessary. Only the final generic
selection below a stationary bad set uses countability.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {n : Nat} {φ : UnarySchema n} {a ρ : Env M n}
  {w δ W κ θ X c R P V b D σ A : M.Domain}

set_option maxHeartbeats 1400000 in
theorem issue30_no_bad_generic
    (wd : Woodin_d I δ) (rank : V_d I δ W)
    (defn : Issue30Defines φ a w A) (agree : Issue30TwoStep C φ a w δ)
    (tower : Issue30TowerTest C φ a w δ)
    (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ) (below : M.mem θ δ)
    {Q T S : M.Domain} (carrier : Ct_carrier_d I w W Q)
    (ord : ∀ d e, Entry_d M d e T ↔ M.mem d Q ∧ M.mem e Q ∧ Ft_le_d d e)
    (un : M.IsUnionOf X S) (bad : ∀ Y, M.mem Y S → Issue30Bad C w X P V σ A Y)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G) (gs : G S) : False := by
  have xW := ZF.v_mem_l I Z h.rank rank below
  have tr := v_transitive_l I h.rank
  have O := ct_order_l Z carrier ord
  have CN := ft_models_zfc_l C h.omega rank (carrier.refines_l I) ord g
  have ZE := preserves_zf_l O Z g
  obtain ⟨i,π,ii,ifull,ic,ig,pi,pf,copies,B,p,t,s,a',bt,pb,tb,sb,be,pe,te,se,ai,fail⟩ :=
    issue30_failure_at_seed C h.omega wd rank carrier ord xW tr un h.px h.vx h.sx bad g gs
  obtain ⟨Y,sub,gh,x,fx,pick⟩ := issue30_bad_real C CN ZE h i ii ifull π pi pf
    bt pb tb sb be pe te se fail
  obtain ⟨k,ki,kf,kg,_,_,_,ou,size,gl,iso⟩ := issue30_second_forcing C h.omega
    wd rank carrier O h.order g gs i ii ifull ic sub gh
  obtain ⟨y,fy,same,no⟩ := pick k ki kf kg
  have small : ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I P μ := by
    obtain ⟨μ,mt,sm⟩ := ZFC.inaccessible_member_small_l C h.omega h.above h.regular h.strong h.rank h.px
    exact ⟨μ,(v_ordinal_l I rank).transitive θ below μ mt,sm⟩
  obtain ⟨l,li,lf,base,reads⟩ :=
    issue30_two_step_reads C agree small h.order gh O g i ig k kg _ _ _ ou size gl iso
  have eq := same l li lf base
  have toTower := issue30_image_reads C h.omega rank carrier ord g defn tower
    i ig π pi pf copies a' ai x fx
  have step := reads y fy
  rw [eq] at step
  exact no (step.trans toTower)

set_option maxHeartbeats 1600000 in
theorem issue30_club_countable (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (wd : Woodin_d I δ)
    (defn : Issue30Defines φ a w A) (agree : Issue30TwoStep C φ a w δ)
    (tower : Issue30TowerTest C φ a w δ)
    (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ) (below : M.mem θ δ) :
    ∃ L f, Fseq_space_d I w X L ∧ M.IsSetFunctionFromTo I f L X ∧
      ∀ Y, Fs_closed_d I w f Y → ¬ Issue30Bad C w X P V σ A Y := by
  obtain ⟨u,onto⟩ := count
  have wd' := wd
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd'
  obtain ⟨W,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have xW := ZF.v_mem_l I Z h.rank rank below
  obtain ⟨S,bad⟩ := issue30_bad_set C w X P V σ A
  obtain ⟨L,space⟩ := ZF.fseq_space_exists_l I Z h.omega X
  obtainₛ U,power := ⟪𝒫(X)⟫
  have sW := v_subset_mem_l I rank (v_power_mem_l I rank reg.isLimitOrdinal xW power)
    (fun Y hy => (power Y).mpr ((bad Y).mp hy).1)
  have notstat : ¬ Cs_stationary_d I w X L S := by
    intro stat
    obtain ⟨Q,carrier⟩ := ct_carrier_exists_l I Z w W
    obtain ⟨T,ord,O,_⟩ := ct_order_exists_l Z carrier
    have un := stat.1.union_l I Z h.omega
    have sQ := (carrier S).mpr ⟨⟨sW,X,L,un,stat.1⟩,stat.2⟩
    obtain ⟨G,g,gs⟩ := internal_generic_l O u onto sQ
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ sQ))
    exact issue30_no_bad_generic C wd rank defn agree tower h below carrier ord un
      (fun Y hy => (bad Y).mp hy) g gs
  obtainₛ f₀,fn₀,_ := ⟪L ↦ w⟫ using I via h.wx
  apply Classical.byContradiction
  intro no
  have all f (fn : M.IsSetFunctionFromTo I f L X) : ∃ Y, M.mem Y S ∧ Fs_closed_d I w f Y := by
    apply Classical.byContradiction
    intro none
    exact no ⟨L,f,space,fn,fun Y closed fail => none ⟨Y,(bad Y).mpr fail,closed⟩⟩
  obtain ⟨Y,hy,_⟩ := all f₀ fn₀
  exact notstat ⟨⟨space,fun Y hv => ((bad Y).mp hv).1,⟨Y,hy⟩,all⟩,
    fun Y hv => ((bad Y).mp hv).2.1⟩

/-- Directly choose the source, name, club, and trees. Nothing is
assumed about the rank of the formula parameters. -/
theorem issue30_local_pair_countable {ℝ : M.Domain}
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (real : Baire_d I w ℝ) (wd : Woodin_d I δ)
    (defn : Issue30Defines φ a w A) (agree : Issue30TwoStep C φ a w δ)
    (tower : Issue30TowerTest C φ a w δ)
    (big : M.mem w κ) (kt : M.mem κ θ) (below : M.mem θ δ)
    (reg : M.IsRegularCardinal I θ) (str : M.IsStrongLimitCardinal I θ) :
    ∃ P V, Fseq_space_d I w κ P ∧ Cond_order_d M P V P ∧
      (∀ p q, Entry_d M p q V ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p) ∧
      ∃ H Y F T S, GroundPair Z w ℝ A H Y F T S ∧ Cr_force_cover_d (M:=M) P V w Y F T S := by
  obtain ⟨_,_,_,P,V,_,_,_,_,h⟩ := issue30_make_probe C φ a real.1 big kt reg str
  obtain ⟨L,f,space,ff,avoid⟩ := issue30_club_countable C count wd defn agree tower h below
  exact ⟨P,V,h.space,h.order,h.read,h.pair real space ff avoid⟩

#print axioms issue30_no_bad_generic
#print axioms issue30_club_countable
#print axioms issue30_local_pair_countable
end UltimateL.Intro.WeakCollapse
