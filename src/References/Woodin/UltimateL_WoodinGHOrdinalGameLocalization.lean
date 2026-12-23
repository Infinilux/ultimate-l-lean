import UltimateL_WoodinGHTreeBelowSeedTheta
import UltimateL_WoodinGHReflectingRanks
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness

/-! Descend uncountable ordinal-game strategies through the genuine
inner powerset supplied by the bounded Moschovakis coding lemma. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k

include Z W in
private theorem fn_image {a b f : N.Domain} : Fn0_d a b f ↔ Fn0_d (e.map a) (e.map b) (e.map f) := by
  let ρ : Env N 3 := ⟨fun i => [a,b,f].get i,fun _ => a⟩
  exact (fn0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
      (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))

include Z W in
private theorem ord_image {a : N.Domain} : N.IsOrdinal a ↔ M.IsOrdinal (e.map a) := by
  let ρ : Env N 1 := ⟨fun _ => a,fun _ => a⟩
  exact (KP.ord0_sat_l k ρ (.bound 0)).symm.trans
    ((delta0_image_l e.map e.inj e.full (KP.ord0_delta_l ..) ρ).trans
      (KP.ord0_sat_l K (image_env_l e.map ρ) (.bound 0)))

private theorem power_functions {w R θ μ X Y B : N.Domain}
    (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (ord : N.IsOrdinal θ)
    (norm : N.IsSetFunctionFromTo I μ R θ) (onto : N.IsSetSurjectiveOnto I μ R θ)
    (prod : N.IsCartesianProduct I B X Y) (small : N.CardinalLessOrEqual I B θ) :
    ∀ f, Fn0_d (e.map X) (e.map Y) f → ∃ g : N.Domain, Fn0_d X Y g ∧ e.map g=f := by
  have norm' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full norm
  have surj : ∀ i, M.mem i (e.map θ) → ∃ r, M.mem r (e.map R) ∧ Rd_entry_d r i (e.map μ) := by
    intro i it
    obtain ⟨j,jt,rfl⟩ := (e.full θ i).mp it
    obtain ⟨x,xr,xj⟩ := onto j jt
    exact ⟨e.map x,(image_member_l e.map e.inj e.full).mpr xr,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 x j μ).mp xj⟩
  obtain ⟨h,inj⟩ := small
  obtain ⟨pow,_,wherePow⟩ := gh_coded_powerset_ad Z k e real ad ((ord_image Z W e).mp ord) norm'.1.2 surj inj
  have prod' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  intro f ff
  have sub : M.MemberSubset f (e.map B) := by
    intro p pf
    obtain ⟨x,xx,y,yy,xy⟩ := ff.1 p pf
    exact (prod' p).mpr ⟨x,xx,y,yy,xy⟩
  obtain ⟨g,_,eq⟩ := (e.full pow f).mp ((wherePow f).mpr sub)
  exact ⟨g,(fn_image Z W e).mpr (eq.symm ▸ ff),eq⟩

/-- For every λ below the *inner* Θ, the two models have exactly
the same complete ordinal plays and the same strategy functions on
all finite λ-histories. Neither λ nor the strategy is assumed countable. -/
theorem gh_ordinal_game_graphs {w R θ α H : N.Domain}
    (localReal : Baire_d I w R) (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (lt : N.mem α θ) (hist : Fseq_space_d I w α H) :
    (∀ x, Fn0_d (e.map w) (e.map α) x → ∃ a, Fn0_d w α a ∧ e.map a=x) ∧
    (∀ σ, Fn0_d (e.map H) (e.map α) σ → ∃ a, Fn0_d H α a ∧ e.map a=σ) := by
  obtain ⟨μ,F,mo,wm,lm,fn,onto⟩ := gh_seed_norm W localReal th lt
  have hw := localReal.1
  obtain ⟨s,so,sm⟩ := KP.ordinal_successor_l k mo
  have inside (n : N.Domain) (p : n=μ ∨ N.mem n μ) : N.mem n s :=
    p.elim (fun e => e ▸ sm.predecessor_mem) (fun h => (sm n).mpr (.inl h))
  obtain ⟨ν,ns,inf,ls,wt⟩ := ZF.common_cardinal_l I W so (inside w wm) (inside α lm) (inside w wm)
  have vm : N.MemberSubset ν μ := ((sm ν).mp ns).elim mo.transitive.memberSubset
    (fun eq n nv => (eq n).mp nv)
  have cap := ZF.exists_inclusionInjection W I vm
  have histSmall := ZF.fseq_bound_l I W hw inf ls hist
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct W I w α
  obtain ⟨Q,q⟩ := ZF.exists_cartesianProduct W I H α
  obtain ⟨i,ii⟩ := ZF.infinite_product_l I W hw inf wt ls p
  obtain ⟨j,jj⟩ := ZF.infinite_product_l I W hw inf histSmall ls q
  obtain ⟨a,aa⟩ := cap
  exact ⟨power_functions Z W e real ad mo fn onto p (ZF.exists_compositionInjection W I ii aa),
    power_functions Z W e real ad mo fn onto q (ZF.exists_compositionInjection W I jj aa)⟩

#print axioms gh_ordinal_game_graphs

variable (player : Bool) in
set_predicate GhOrdinalPlay / ghOrdinalPlay_m (w α H V σ x) in M using Z.1 :=
  ⟪∀ n ∈ w, Gs_turn_d[player] (V,n) →
    ∀ s ∈ H, Fn0_d(n,α,s) → s ⊆ x → ∀ a ∈ α, rd_entry0_sat_l(n,a,x) → rd_entry0_sat_l(s,a,σ)⟫

theorem ghOrdinalPlay_delta {d} (p : Bool) (w α H V σ x : Term d) :
    (ghOrdinalPlay_m p w α H V σ x).IsDelta0 :=
  .forallMem _ (.imp (gs_turn_delta_l ..) (.forallMem _ (.imp (fn0_delta_l ..) (.imp (.atom ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

variable (player : Bool) in
set_predicate GhOrdinalWin / ghOrdinalWin_m (w α H V P A σ) in M using Z.1 :=
  ⟪Fn0_d(H,α,σ) ∧ ∀ x ∈ P, GhOrdinalPlay[player] (w,α,H,V,σ,x) → (if player then x ∈ A else x ∉ A)⟫

theorem ghOrdinalWin_delta {d} (p : Bool) (w α H V P A σ : Term d) :
    (ghOrdinalWin_m p w α H V P A σ).IsDelta0 := by
  cases p
  · exact .conj (fn0_delta_l ..) (.forallMem _ (.imp (ghOrdinalPlay_delta ..) (.neg (.mem _ _))))
  · exact .conj (fn0_delta_l ..) (.forallMem _ (.imp (ghOrdinalPlay_delta ..) (.mem _ _)))

include W Z in
private theorem win_image (p : Bool) {w α H V P A σ : N.Domain} :
    GhOrdinalWin (M:=N) p w α H V P A σ ↔
      GhOrdinalWin (M:=M) p (e.map w) (e.map α) (e.map H) (e.map V) (e.map P) (e.map A) (e.map σ) := by
  let ρ : Env N 7 := ⟨fun i => [w,α,H,V,P,A,σ].get i,fun _ => w⟩
  exact (ghOrdinalWin_sat_l W p W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l e.map e.inj e.full (ghOrdinalWin_delta p ..) ρ).trans
      (ghOrdinalWin_sat_l Z p Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

/-- The bounded play and payoff genuinely describe the usual game on α.
Its clock agrees with the native even/odd clock; no enumeration of α is used. -/
theorem gh_ordinal_win_iff_native {w α H V P A σ : M.Domain} (p : Bool)
    (hw : M.IsOmega w) (hist : Fseq_space_d J w α H) (runs : M.IsFunctionSpace J P w α)
    (parity : Gs_parity_d (M:=M) w V) :
    GhOrdinalWin (M:=M) p w α H V P A σ ↔
      Fn0_d H α σ ∧ ∀ x, Fn0_d w α x → Gm_follows_d J p w σ x → (if p then M.mem x A else ¬M.mem x A) := by
  have turn (n) (nw : M.mem n w) : Gs_turn_d (M:=M) p V n ↔ Gm_turn_d J p w n := by
    cases p
    · exact not_congr ((gs_parity_iff_l Z hw).mp parity n nw)
    · exact (gs_parity_iff_l Z hw).mp parity n nw
  have follows {x} (xf : M.IsSetFunctionFromTo J x w α) :
      GhOrdinalPlay (M:=M) p w α H V σ x ↔ Gm_follows_d J p w σ x := by
    constructor
    · intro h n nw owns s sx a na
      obtain ⟨t,tf,rest,_⟩ := ds_prefix_l J Z hw xf nw
      obtain rfl := rest.eq Z.1 sx
      exact h n nw ((turn n nw).mpr owns) t ((hist t).mpr ⟨n,nw,tf⟩) (fn0_of_function_l K tf)
        ((ds_restrict_iff_l J tf xf.1).mp rest) a (xf.output_mem_of_pairMember na) na
    · intro h n nw owns s _ sf sx a _ na
      exact h n nw ((turn n nw).mp owns) s ((ds_restrict_iff_l J (fn0_function_l K sf) xf.1).mpr sx) a na
  exact ⟨fun ⟨sf,win⟩ => ⟨sf,fun x xf h => win x ((runs x).mpr (fn0_function_l K xf))
    ((follows (fn0_function_l K xf)).mpr h)⟩,fun ⟨sf,win⟩ => ⟨sf,fun x xp h =>
      win x (fn0_of_function_l K ((runs x).mp xp)) ((follows ((runs x).mp xp)).mp h)⟩⟩

/-- For each side of the game, given any inner payoff on α^ω, existence
of a genuine winning strategy is absolute. This is a strategy transfer,
not an assertion that arbitrary ordinal games are determined. -/
theorem gh_ordinal_strategy_absolute {w R θ α H V P A : N.Domain} (p : Bool)
    (localReal : Baire_d I w R) (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (lt : N.mem α θ) (hist : Fseq_space_d I w α H)
    (runs : N.IsFunctionSpace I P w α) (parity : Gs_parity_d (M:=N) w V) :
    (∃ σ, GhOrdinalWin (M:=N) p w α H V P A σ) ↔
      (∃ s, Fn0_d (e.map H) (e.map α) s ∧ ∀ x, Fn0_d (e.map w) (e.map α) x →
        Gm_follows_d J p (e.map w) s x → (if p then M.mem x (e.map A) else ¬M.mem x (e.map A))) := by
  obtain ⟨plays,strategies⟩ := gh_ordinal_game_graphs Z W e localReal real ad th lt hist
  have hist' := image_fseq_l W Z e.map e.inj e.full localReal.1 real.1 hist
  have runs' : M.IsFunctionSpace J (e.map P) (e.map w) (e.map α) := by
    intro x
    constructor
    · intro xp
      obtain ⟨b,bp,rfl⟩ := (e.full P x).mp xp
      exact image_function_l e.map e.inj e.full ((runs b).mp bp)
    · intro xf
      obtain ⟨b,bf,rfl⟩ := plays x (fn0_of_function_l K xf)
      exact (image_member_l e.map e.inj e.full).mpr ((runs b).mpr (fn0_function_l k bf))
  have parity' : Gs_parity_d (M:=M) (e.map w) (e.map V) := by
    let ρ : Env N 2 := ⟨fun i => [w,V].get i,fun _ => w⟩
    exact (gs_parity_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e.map e.inj e.full (gs_parity_delta_l ..) ρ).mp
        ((gs_parity_sat_l W.1 ρ (.bound 0) (.bound 1)).mpr parity))
  constructor
  · rintro ⟨s,win⟩
    exact ⟨e.map s,(gh_ordinal_win_iff_native Z p real.1 hist' runs' parity').mp ((win_image Z W e p).mp win)⟩
  · rintro ⟨f,ff,win⟩
    obtain ⟨s,_,rfl⟩ := strategies f ff
    exact ⟨s,(win_image Z W e p).mpr ((gh_ordinal_win_iff_native Z p real.1 hist' runs' parity').mpr ⟨ff,win⟩)⟩

#print axioms gh_ordinal_strategy_absolute
#print axioms gh_ordinal_win_iff_native
end UltimateL.Intro.RankMarker
