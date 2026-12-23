import UltimateL_WoodinGHOrdinalGameLocalization
import UltimateL_WoodinGHSCSCarrierSeparation

/-! Native product-topology continuity and localization of the actual payoff
of a game on an ordinal. All input and output cylinders have internal finite
length. In particular the input alphabet need not be countable. -/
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

/-- Equality of the two runs on the cylinder of length n. -/
set_predicate GhOrdinalPrefixAgree / ghOrdinalPrefixAgree_m (n U x y) in M using Z.1 :=
  ⟪∀ i ∈ n, ∀ v ∈ U, rd_entry0_sat_l(i,v,x) ↔ rd_entry0_sat_l(i,v,y)⟫

theorem ghOrdinalPrefixAgree_delta {d} (n U x y : Term d) :
    (ghOrdinalPrefixAgree_m n U x y).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

/-- F really is a function from the complete α-play space P to Baire space
R; at each play, each requested output prefix is forced by one input prefix. -/
set_predicate GhOrdinalContinuous / ghOrdinalContinuous_m (w α P R F) in M using Z.1 :=
  ⟪Fn0_d(P,R,F) ∧ ∀ x ∈ P, ∀ u ∈ R, rd_entry0_sat_l(x,u,F) → ∀ i ∈ w, ∃ n ∈ w,
    ∀ y ∈ P, GhOrdinalPrefixAgree(n,α,x,y) → ∀ v ∈ R, rd_entry0_sat_l(y,v,F) →
      GhOrdinalPrefixAgree(i,w,u,v)⟫

theorem ghOrdinalContinuous_delta {d} (w α P R F : Term d) :
    (ghOrdinalContinuous_m w α P R F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.forallMem _ (.existsMem _ (.forallMem _ (.imp (ghOrdinalPrefixAgree_delta ..)
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (ghOrdinalPrefixAgree_delta ..))))))))))

/-- A is the literal entire continuous preimage of B, not just a name
guaranteeing agreement for countably many tested runs. -/
set_predicate GhOrdinalPreimage / ghOrdinalPreimage_m (P B F A) in M using Z.1 :=
  ⟪A ⊆ P ∧ ∀ x ∈ P, x ∈ A ↔ ∃ v ∈ B, rd_entry0_sat_l(x,v,F)⟫

theorem ghOrdinalPreimage_delta {d} (P B F A : Term d) :
    (ghOrdinalPreimage_m P B F A).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))

include Z W in
/-- Lift the original continuous F together with its exact preimage through
a full map. The strategy-localization theorem below identifies the ambient
play set P with *all* ambient λ-runs. -/
theorem gh_ordinal_continuous_image {w α P R F : N.Domain}
    (h : GhOrdinalContinuous w α P R F) :
    GhOrdinalContinuous (e.map w) (e.map α) (e.map P) (e.map R) (e.map F) := by
  let ρ : Env N 5 := ⟨fun i => [w,α,P,R,F].get i,fun _ => w⟩
  exact (ghOrdinalContinuous_sat_l Z Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((delta0_image_l e.map e.inj e.full (ghOrdinalContinuous_delta ..) ρ).mp
      ((ghOrdinalContinuous_sat_l W W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr h))

include Z W in
theorem gh_ordinal_preimage_image {P B F A : N.Domain} (h : GhOrdinalPreimage P B F A) :
    GhOrdinalPreimage (e.map P) (e.map B) (e.map F) (e.map A) := by
  let ρ : Env N 4 := ⟨fun i => [P,B,F,A].get i,fun _ => P⟩
  exact (ghOrdinalPreimage_sat_l Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e.map e.inj e.full (ghOrdinalPreimage_delta ..) ρ).mp
      ((ghOrdinalPreimage_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))

include Z in
theorem gh_ordinal_preimage_exists (P B F : M.Domain) :
    ∃ A, GhOrdinalPreimage (M:=M) P B F A := by
  obtainₛ A,rd := ⟪x ∈ P | ∃ v ∈ B, rd_entry0_sat_l(x,v,F)⟫ using J
  exact ⟨A,fun x hx => ((rd x).mp hx).1,fun x xp =>
    ⟨fun h => ((rd x).mp h).2,fun h => (rd x).mpr ⟨xp,h⟩⟩⟩

/-- The same player wins the actual inner and outer game G(F,B) when the
outer move set is the given ordinal below the *inner* Θ. The outer test is
written pointwise using F and B, with no assumption on a hidden payoff. -/
theorem gh_ordinal_pullback_strategy {w R θ α H V P B F : N.Domain} (p : Bool)
    (localReal : Baire_d I w R) (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (lt : N.mem α θ) (hist : Fseq_space_d I w α H)
    (runs : N.IsFunctionSpace I P w α) (parity : Gs_parity_d (M:=N) w V)
    (cont : GhOrdinalContinuous w α P R F) :
    GhOrdinalContinuous (e.map w) (e.map α) (e.map P) (e.map R) (e.map F) ∧
    ∃ A, GhOrdinalPreimage P B F A ∧
      ((∃ s, GhOrdinalWin (M:=N) p w α H V P A s) ↔
        ∃ s, Fn0_d (e.map H) (e.map α) s ∧ ∀ x, Fn0_d (e.map w) (e.map α) x →
          Gm_follows_d J p (e.map w) s x →
            (if p then (∃ v, M.mem v (e.map B) ∧ Rd_entry_d x v (e.map F))
             else ¬∃ v, M.mem v (e.map B) ∧ Rd_entry_d x v (e.map F))) := by
  obtain ⟨A,ha⟩ := gh_ordinal_preimage_exists W P B F
  have oa := gh_ordinal_preimage_image Z W e ha
  obtain ⟨plays,_⟩ := gh_ordinal_game_graphs Z W e localReal real ad th lt hist
  have pull (x) (xf : Fn0_d (e.map w) (e.map α) x) :
      M.mem x (e.map A) ↔ ∃ v, M.mem v (e.map B) ∧ Rd_entry_d x v (e.map F) := by
    obtain ⟨t,tf,rfl⟩ := plays x xf
    exact oa.2 _ ((image_member_l e.map e.inj e.full).mpr ((runs t).mpr (fn0_function_l k tf)))
  refine ⟨gh_ordinal_continuous_image Z W e cont,A,ha,?_⟩
  rw [gh_ordinal_strategy_absolute Z W e p localReal real ad th lt hist runs parity]
  constructor <;> rintro ⟨s,sf,win⟩ <;> refine ⟨s,sf,fun x xf fol => ?_⟩
  · cases p
    · exact fun h => win x xf fol ((pull x xf).mpr h)
    · exact (pull x xf).mp (win x xf fol)
  · cases p
    · exact fun h => win x xf fol ((pull x xf).mp h)
    · exact (pull x xf).mpr (win x xf fol)

/-- Every nonempty ordinal below the inner Θ is below the outer Θ. In
particular the outer ordinal-game theorem is applied at its own true bound,
not at a Theta silently assumed absolute. -/
theorem gh_ordinal_theta_bound {R θ α : N.Domain} {θ' : M.Domain}
    (inner : Theta I R θ) (outer : Theta J (e.map R) θ') (lt : N.mem α θ) :
    M.mem (e.map α) θ' := by
  let ρ : Env N 1 := ⟨fun _ => α,fun _ => α⟩
  have oa : M.IsOrdinal (e.map α) := (KP.ord0_sat_l K (image_env_l e.map ρ) (.bound 0)).mp
    ((delta0_image_l e.map e.inj e.full (KP.ord0_delta_l ..) ρ).mp
      ((KP.ord0_sat_l k ρ (.bound 0)).mpr (inner.1.mem lt)))
  have miss (b : N.Domain) (hb : N.mem b θ) (eq : e.map b=θ') : False := by
    obtain ⟨d,dθ⟩ := outer.2.1.1
    obtain ⟨c,cb,_⟩ := (e.full b d).mp (eq ▸ dθ)
    have hex : ∃ f, N.IsSetFunctionFromTo I f R b ∧ N.IsSetSurjectiveOnto I f R b :=
      Classical.byContradiction fun none => inner.2.2 b hb ⟨⟨c,cb⟩,none⟩
    obtain ⟨f,ff,onto⟩ := hex
    apply outer.2.1.2
    refine ⟨e.map f,eq ▸ image_function_l e.map e.inj e.full ff,?_⟩
    intro v vθ
    obtain ⟨j,jb,rfl⟩ := (e.full b v).mp (eq ▸ vθ)
    obtain ⟨u,uR,uj⟩ := onto j jb
    exact ⟨e.map u,(image_member_l e.map e.inj e.full).mpr uR,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 u j f).mp uj⟩
  rcases KP.ordinal_trichotomy_l K oa outer.1 with eq|yes|no
  · exact (miss α lt eq).elim
  · exact yes
  · obtain ⟨b,ba,eq⟩ := (e.full α θ').mp no
    exact (miss b (inner.1.transitive α lt b ba) eq).elim

/-- Object-language ordinal determinacy on nonempty move alphabets.
For the empty alphabet player I has no legal first move; a strategy
on all histories is needed only for a nonempty game. -/
set_predicate GhOrdinalDeterminacy / ghOrdinalDeterminacy_m (w R θ) in M using Z, J, Z.1 :=
  ⟪∀ α ∈ θ, (∃ d, d ∈ α) → ∀ H P V B F,
    fseq_space_sat_l(w,α,H) → (∀ x, x ∈ P ↔ Fn0_d(w,α,x)) → Gs_parity_d(w,V) →
    B ⊆ R → GhOrdinalContinuous(w,α,P,R,F) →
    ∃ A, GhOrdinalPreimage(P,B,F,A) ∧
    ((∃ s, GhOrdinalWin[true] (w,α,H,V,P,A,s)) ∨ (∃ s, GhOrdinalWin[false] (w,α,H,V,P,A,s)))⟫

/-- The outer SCS ordinal-game theorem, on arbitrary nonempty alphabets
less than the ambient Θ. This is a source proposition, not an axiom. -/
def GhOrdinalSCSGames (w R θ : M.Domain) : Prop :=
  ∀ α, M.mem α θ → (∃ a, M.mem a α) → ∀ H P V B F,
    Fseq_space_d J w α H → M.IsFunctionSpace J P w α → Gs_parity_d (M:=M) w V →
    GhTwoSuslin Z w R B → GhOrdinalContinuous w α P R F →
    ∃ p : Bool, ∃ s, Fn0_d H α s ∧ ∀ x, Fn0_d w α x → Gm_follows_d J p w s x →
      (if p then (∃ v, M.mem v B ∧ Rd_entry_d x v F) else ¬∃ v, M.mem v B ∧ Rd_entry_d x v F)

/-- If the two trees for each *inner* set of reals are available in the
outer model, only the outer SCS ordinal-game theorem is needed. Neither
the trees nor an outer winning strategy are assumed to be inner objects. -/
theorem gh_ordinal_determinacy_of_outer_scs {w R θ : N.Domain} {θ' : M.Domain}
    (localReal : Baire_d I w R) (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (outer : Theta J (e.map R) θ')
    (two : ∀ B, N.MemberSubset B R → GhTwoSuslin Z (e.map w) (e.map R) (e.map B))
    (games : GhOrdinalSCSGames Z (e.map w) (e.map R) θ') :
    GhOrdinalDeterminacy W w R θ := by
  intro α lt nz H P V B F hist pfn parity sub cont
  have runs : N.IsFunctionSpace I P w α := fun x =>
    (pfn x).trans ⟨fn0_function_l k,fn0_of_function_l k⟩
  obtain ⟨plays,_⟩ := gh_ordinal_game_graphs Z W e localReal real ad th lt hist
  have all : M.IsFunctionSpace J (e.map P) (e.map w) (e.map α) := by
    intro x
    constructor
    · intro xp
      obtain ⟨a,ap,rfl⟩ := (e.full P x).mp xp
      exact image_function_l e.map e.inj e.full ((runs a).mp ap)
    · intro xf
      obtain ⟨a,af,rfl⟩ := plays x (fn0_of_function_l K xf)
      exact (image_member_l e.map e.inj e.full).mpr ((pfn a).mpr af)
  have clock : Gs_parity_d (M:=M) (e.map w) (e.map V) := by
    let ρ : Env N 2 := ⟨fun i => [w,V].get i,fun _ => w⟩
    exact (gs_parity_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e.map e.inj e.full (gs_parity_delta_l ..) ρ).mp
        ((gs_parity_sat_l W.1 ρ (.bound 0) (.bound 1)).mpr parity))
  obtain ⟨a,ha⟩ := nz
  obtain ⟨p,wins⟩ := games _ (gh_ordinal_theta_bound Z W e th outer lt)
    ⟨e.map a,(image_member_l e.map e.inj e.full).mpr ha⟩ _ _ _ _ _
    (image_fseq_l W Z e.map e.inj e.full localReal.1 real.1 hist) all clock
    (two B sub) (gh_ordinal_continuous_image Z W e cont)
  obtain ⟨_,A,pre,eq⟩ := gh_ordinal_pullback_strategy Z W e p localReal real ad th lt hist runs parity cont (B:=B)
  refine ⟨A,pre,?_⟩
  cases p
  · exact .inr (eq.mpr wins)
  · exact .inl (eq.mpr wins)

#print axioms gh_ordinal_determinacy_of_outer_scs
#print axioms gh_ordinal_pullback_strategy
end UltimateL.Intro.RankMarker
