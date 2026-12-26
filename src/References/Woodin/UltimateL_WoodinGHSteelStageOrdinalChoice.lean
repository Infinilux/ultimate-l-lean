import UltimateL_WoodinGHSteelFirstStageHC
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

/-- Renaming the slots of a bounded-stage read changes only its actual
finite parameter row. -/
theorem gh_steel_stage_rename {n m : Nat} (D : M.Domain) (φ : Formula 1 n)
    (r : Fin n → Fin m) (ρ : Env M m) :
    Lr_env_d D ρ.free (φ.rename r) ρ.bound ↔ Lr_env_d D ρ.free φ (ρ.bound ∘ r) := by
  induction φ generalizing m with
  | falsum | truth => rfl
  | mem s t =>
    exact Formula.satisfies_rename ρ r (.mem s t)
  | atom sym h ts =>
    exact Formula.satisfies_rename ρ r (.atom sym h ts)
  | neg _ ih => exact not_congr (ih r ρ)
  | conj _ _ ih jh => exact and_congr (ih r ρ) (jh r ρ)
  | disj _ _ ih jh => exact or_congr (ih r ρ) (jh r ρ)
  | imp _ _ ih jh => exact imp_congr (ih r ρ) (jh r ρ)
  | iff _ _ ih jh => exact iff_congr (ih r ρ) (jh r ρ)
  | existsE φ ih =>
    let r' : Fin (_+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ r)
    refine exists_congr fun x => and_congr_right fun _ => ?_
    let η : Env M (m+1) := ⟨Fin.cases x ρ.bound,ρ.free⟩
    have row : η.bound ∘ r' = Fin.cases x (ρ.bound ∘ r) :=
      funext (Fin.cases rfl (fun _ => rfl))
    have lift : Definitional.Term.liftSubstitution (Definitional.Term.bound ∘ r) =
        Definitional.Term.bound ∘ r' := funext (Fin.cases rfl (fun _ => rfl))
    rw [lift]
    exact (ih r' η).trans (Iff.of_eq (congrArg (Lr_env_d D ρ.free φ) row))
  | forallE φ ih =>
    let r' : Fin (_+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ r)
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    let η : Env M (m+1) := ⟨Fin.cases x ρ.bound,ρ.free⟩
    have row : η.bound ∘ r' = Fin.cases x (ρ.bound ∘ r) :=
      funext (Fin.cases rfl (fun _ => rfl))
    have lift : Definitional.Term.liftSubstitution (Definitional.Term.bound ∘ r) =
        Definitional.Term.bound ∘ r' := funext (Fin.cases rfl (fun _ => rfl))
    rw [lift]
    exact (ih r' η).trans (Iff.of_eq (congrArg (Lr_env_d D ρ.free φ) row))

/-- Eliminate one leading ordinal slot by selecting the least viable
ordinal of the exact stage D. The predicate P controls viability; the
formula Q only reads the chosen value, never participates in selection. -/
noncomputable def ghStageChooseOrdinal_m {n} (P Q : Formula 1 (n+1)) : Formula 1 n :=
  .existsE (.conj (KP.ord0_m .newest) (.conj P
    (.conj (Formula.forallMem .newest (.neg (P.rename (Fin.cases 0 (fun i => i.succ.succ))))) Q)))

noncomputable def ghStageExistsOrdinal_m {n} (P : Formula 1 (n+1)) : Formula 1 n :=
  .existsE (.conj (KP.ord0_m .newest) P)

theorem gh_stage_choose_ordinal_closed {n} (P Q : Formula 1 (n+1))
    (p : P.FreeClosed) (q : Q.FreeClosed) : (ghStageChooseOrdinal_m P Q).FreeClosed := by
  simp only [ghStageChooseOrdinal_m,Definitional.Formula.FreeClosed,Formula.forallMem]
  exact ⟨KP.ord0_m_freeClosed _ rfl,p,⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename _ _).mpr p⟩,q⟩

theorem gh_stage_exists_ordinal_closed {n} (P : Formula 1 (n+1))
    (p : P.FreeClosed) : (ghStageExistsOrdinal_m P).FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl,p⟩

private theorem stage_ord_read (Z : M.Models ZF) {D : M.Domain}
    (tr : M.TransitiveSet D) {n} (ρ : Env M n)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D) {a}
    (aD : M.mem a D) :
    Lr_env_d D ρ.free (KP.ord0_m (.newest : Term (n+1))) (Fin.cases a ρ.bound) ↔ M.IsOrdinal a := by
  let σ : Env M (n+1) := ⟨Fin.cases a ρ.bound,ρ.free⟩
  exact (gh_steel_stage_delta tr (KP.ord0_delta_l (.newest : Term (n+1))) σ
    (Fin.cases aD bound) free).trans (KP.ord0_sat_l (ZF.modelsKP Z) σ .newest)

theorem gh_stage_exists_ordinal_read (Z : M.Models ZF) {D : M.Domain}
    (tr : M.TransitiveSet D) {n} (P : Formula 1 (n+1)) (ρ : Env M n)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D) :
    Lr_env_d D ρ.free (ghStageExistsOrdinal_m P) ρ.bound ↔
      ∃ a, M.mem a D ∧ M.IsOrdinal a ∧ Lr_env_d D ρ.free P (Fin.cases a ρ.bound) := by
  exact exists_congr fun a => and_congr_right fun ha =>
    and_congr (stage_ord_read Z tr ρ bound free ha) Iff.rfl

theorem gh_stage_choose_ordinal_read (Z : M.Models ZF) {D : M.Domain}
    (tr : M.TransitiveSet D) {n} (P Q : Formula 1 (n+1)) (ρ : Env M n)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D) :
    Lr_env_d D ρ.free (ghStageChooseOrdinal_m P Q) ρ.bound ↔
      ∃ a, M.mem a D ∧ M.IsOrdinal a ∧ Lr_env_d D ρ.free P (Fin.cases a ρ.bound) ∧
        (∀ b, M.mem b a → ¬ Lr_env_d D ρ.free P (Fin.cases b ρ.bound)) ∧
        Lr_env_d D ρ.free Q (Fin.cases a ρ.bound) := by
  unfold ghStageChooseOrdinal_m
  simp only [Formula.forallMem,Lr_env_d]
  refine exists_congr fun a => and_congr_right fun ha =>
    and_congr (stage_ord_read Z tr ρ bound free ha) (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  have check b :
      Lr_env_d D ρ.free (P.rename (Fin.cases 0 (fun i => i.succ.succ))) (Fin.cases b (Fin.cases a ρ.bound)) ↔
      Lr_env_d D ρ.free P (Fin.cases b ρ.bound) := by
    let η : Env M (n+2) := ⟨Fin.cases b (Fin.cases a ρ.bound),ρ.free⟩
    let map : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
    have eq : η.bound ∘ map = Fin.cases b ρ.bound := funext (Fin.cases rfl (fun _ => rfl))
    exact (gh_steel_stage_rename D P map η).trans (Iff.of_eq (congrArg (Lr_env_d D ρ.free P) eq))
  constructor
  · intro all b hb
    exact fun test => all b (tr a ha b hb) hb ((check b).mpr test)
  · intro all b _ hb
    exact fun test => all b hb ((check b).mp test)

/-- An actual native stage witness gives an internally least viable
ordinal even when D is not itself a model of any version of Separation. -/
theorem gh_steel_stage_ordinal_minimum (Z : M.Models ZF) {D : M.Domain}
    {n} (P : Formula 1 (n+1)) (cl : P.FreeClosed) (ρ : Env M n)
    {a} (ha : M.IsOrdinal a) (aD : M.mem a D)
    (yes : Lr_env_d D ρ.free P (Fin.cases a ρ.bound)) :
    ∃ b, M.mem b D ∧ M.IsOrdinal b ∧ Lr_env_d D ρ.free P (Fin.cases b ρ.bound) ∧
      ∀ c, M.mem c b → M.mem c D → ¬ Lr_env_d D ρ.free P (Fin.cases c ρ.bound) := by
  let η : Env M (n+1) := ⟨Fin.cases D ρ.bound,ρ.free⟩
  let slots : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound i.succ.succ)
  let ψ : UnarySchema (n+1) := {code := closedₛ[⟨⟨rfl,rfl⟩,lr_rel_closed_l P cl _ _ rfl
    (Fin.cases rfl (fun _ => rfl))⟩] (.conj (.mem .newest (.bound 1)) (lr_rel_m P (.bound 1) slots))}
  have read b : ψ.denote η b ↔ M.mem b D ∧ Lr_env_d D ρ.free P (Fin.cases b ρ.bound) := by
    have eq : (fun i => (slots i).eval (η.push b)) = Fin.cases b ρ.bound :=
      funext (Fin.cases rfl (fun _ => rfl))
    refine (UnarySchema.read_open _ _ η b).trans ((Formula.satisfies_conj_iff ..).trans (and_congr Iff.rfl ?_))
    exact (lr_rel_open_sat_l P (η.push b) slots (.bound 1)).trans (Iff.of_eq (congrArg (Lr_env_d D ρ.free P) eq))
  obtain ⟨b,ob,hit,least⟩ := ZF.ordinal_min_l Z ψ η ha ((read a).mpr ⟨aD,yes⟩)
  exact ⟨b,((read b).mp hit).1,ob,((read b).mp hit).2,fun c cb cd hc => least c cb ((read c).mpr ⟨cd,hc⟩)⟩

/-- The chosen formula reads the same accepted ordinal for every
possible read Q. A false or true membership query cannot affect the
viability minimum. -/
theorem gh_steel_choose_ordinal_at (Z : M.Models ZF) {D : M.Domain}
    (tr : M.TransitiveSet D) {n} (P Q : Formula 1 (n+1)) (ρ : Env M n)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D)
    {a} (ad : M.mem a D) (oa : M.IsOrdinal a)
    (hit : Lr_env_d D ρ.free P (Fin.cases a ρ.bound))
    (least : ∀ b, M.mem b a → ¬ Lr_env_d D ρ.free P (Fin.cases b ρ.bound)) :
    Lr_env_d D ρ.free (ghStageChooseOrdinal_m P Q) ρ.bound ↔ Lr_env_d D ρ.free Q (Fin.cases a ρ.bound) := by
  refine (gh_stage_choose_ordinal_read Z tr P Q ρ bound free).trans ⟨?_,fun h => ⟨a,ad,oa,hit,least,h⟩⟩
  rintro ⟨b,_,ob,hb,low,read⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob oa with rfl | ab | ba
  · exact read
  · exact (least b ab hb).elim
  · exact (low a ba hit).elim


/-- A literal host-fixed-length row of native ordinal parameters. Each
ordinal is an actual member of the stage; no external well-order of
the model's ordinals is used. -/
def GhStageOrdExtension (D : M.Domain) {k : Nat} (ρ : Env M k) :
    (n : Nat) → Env M (k+n) → Prop
  | 0, τ => τ = ρ
  | n+1, τ => ∃ η : Env M (k+n), ∃ a, GhStageOrdExtension D ρ n η ∧
      M.mem a D ∧ M.IsOrdinal a ∧ τ = η.push a

theorem gh_stage_ord_extension_inside {D : M.Domain} {k : Nat} {ρ : Env M k}
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D)
    {n} {τ : Env M (k+n)} (h : GhStageOrdExtension D ρ n τ) :
    (∀ i, M.mem (τ.bound i) D) ∧ ∀ i, M.mem (τ.free i) D := by
  induction n with
  | zero => subst τ; exact ⟨bound,free⟩
  | succ n ih =>
    obtain ⟨η,a,ext,ha,_,rfl⟩ := h
    obtain ⟨b,f⟩ := ih ext
    exact ⟨Fin.cases ha b,f⟩

/-- Repeated viability projection. -/
noncomputable def ghStageTupleExists_m {k : Nat} :
    (n : Nat) → Formula 1 (k+n) → Formula 1 k
  | 0, P => P
  | n+1, P => ghStageTupleExists_m n (ghStageExistsOrdinal_m P)

/-- Read a membership query at one lexicographically chosen tuple.
The last slot is the independently varying point, excluded entirely
from P and hence from every ordinal selection. -/
noncomputable def ghStageTupleQuery_m {k : Nat} :
    (n : Nat) → Formula 1 (k+n) → Formula 1 (k+n+1) → Formula 1 (k+1)
  | 0, _, Q => Q
  | n+1, P, Q => ghStageTupleQuery_m n (ghStageExistsOrdinal_m P)
      (ghStageChooseOrdinal_m (P.rename Fin.castSucc) Q)

theorem gh_stage_tuple_exists_closed {k n : Nat} (P : Formula 1 (k+n)) (cl : P.FreeClosed) :
    (ghStageTupleExists_m n P).FreeClosed := by
  induction n with
  | zero => exact cl
  | succ n ih => exact ih _ (gh_stage_exists_ordinal_closed P cl)

theorem gh_stage_tuple_query_closed {k n : Nat} (P : Formula 1 (k+n)) (Q : Formula 1 (k+n+1))
    (hp : P.FreeClosed) (hq : Q.FreeClosed) : (ghStageTupleQuery_m n P Q).FreeClosed := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    exact ih (ghStageExistsOrdinal_m P) (ghStageChooseOrdinal_m (P.rename Fin.castSucc) Q)
      (gh_stage_exists_ordinal_closed P hp)
      (gh_stage_choose_ordinal_closed _ Q ((Definitional.Formula.freeClosed_rename _ _).mpr hp) hq)

theorem gh_stage_tuple_exists_read (Z : M.Models ZF) {D : M.Domain} (tr : M.TransitiveSet D)
    {k n : Nat} (P : Formula 1 (k+n)) (ρ : Env M k)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D) :
    Lr_env_d D ρ.free (ghStageTupleExists_m n P) ρ.bound ↔
      ∃ τ, GhStageOrdExtension D ρ n τ ∧ Lr_env_d D τ.free P τ.bound := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨ρ,rfl,h⟩,fun ⟨τ,h,yes⟩ => by
      change τ = ρ at h
      exact h ▸ yes⟩
  | succ n ih =>
    refine (ih (ghStageExistsOrdinal_m P)).trans ?_
    constructor
    · rintro ⟨η,ext,yes⟩
      obtain ⟨b,f⟩ := gh_stage_ord_extension_inside bound free ext
      obtain ⟨a,ad,oa,hit⟩ := (gh_stage_exists_ordinal_read Z tr P η b f).mp yes
      have row : (η.push a).bound = Fin.cases a η.bound := funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨η.push a,⟨η,a,ext,ad,oa,rfl⟩,row.symm ▸ hit⟩
    · rintro ⟨τ,ext,yes⟩
      obtain ⟨η,a,ex,ad,oa,rfl⟩ := ext
      obtain ⟨b,f⟩ := gh_stage_ord_extension_inside bound free ex
      have row : (η.push a).bound = Fin.cases a η.bound := funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨η,ex,(gh_stage_exists_ordinal_read Z tr P η b f).mpr ⟨a,ad,oa,row ▸ yes⟩⟩

private theorem pad_row {k : Nat} (v : Fin k → M.Domain) (u : M.Domain) :
    Fin.lastCases u v ∘ Fin.castSucc = v := funext (fun i => by simp)

private theorem pad_cons {k : Nat} (v : Fin k → M.Domain) (a u : M.Domain) :
    Fin.lastCases u (Fin.cases a v) = (Fin.cases a (Fin.lastCases u v) : Fin (k+2) → M.Domain) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    have eq : Fin.last (k+1) = (Fin.last k).succ := rfl
    rw [eq,Fin.cases_succ,Fin.lastCases_last]
  · simp only [Fin.lastCases_castSucc]
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · have eq : j.succ.castSucc = j.castSucc.succ := rfl
      rw [eq, Fin.cases_succ, Fin.cases_succ, Fin.lastCases_castSucc]

/-- Given one viable ordinal tuple, construct a single actual selected
tuple. The output formula computes arbitrary Q at that tuple for
every actual point u in D; the tuple and its witness do not change
when the point changes. -/
theorem gh_steel_stage_tuple_pick (Z : M.Models ZF) {D : M.Domain} (tr : M.TransitiveSet D)
    {k n : Nat} (P : Formula 1 (k+n)) (cl : P.FreeClosed) (ρ : Env M k)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D)
    (yes : ∃ τ, GhStageOrdExtension D ρ n τ ∧ Lr_env_d D τ.free P τ.bound) :
    ∃ τ, GhStageOrdExtension D ρ n τ ∧ Lr_env_d D τ.free P τ.bound ∧
      ∀ (u : M.Domain), M.mem u D → ∀ Q : Formula 1 (k+n+1),
        Lr_env_d D ρ.free (ghStageTupleQuery_m n P Q) (Fin.lastCases u ρ.bound) ↔
          Lr_env_d D τ.free Q (Fin.lastCases u τ.bound) := by
  induction n with
  | zero =>
    obtain ⟨τ,ext,h⟩ := yes
    change τ = ρ at ext
    subst τ
    exact ⟨ρ,rfl,h,fun _ _ _ => Iff.rfl⟩
  | succ n ih =>
    have pre : ∃ η, GhStageOrdExtension D ρ n η ∧ Lr_env_d D η.free (ghStageExistsOrdinal_m P) η.bound := by
      obtain ⟨τ,ex,hit⟩ := yes
      obtain ⟨η,a,ext,ad,oa,rfl⟩ := ex
      obtain ⟨b,f⟩ := gh_stage_ord_extension_inside bound free ext
      have row : (η.push a).bound = Fin.cases a η.bound := funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨η,ext,(gh_stage_exists_ordinal_read Z tr P η b f).mpr ⟨a,ad,oa,row ▸ hit⟩⟩
    obtain ⟨η,ext,hit,read⟩ := ih (ghStageExistsOrdinal_m P) (gh_stage_exists_ordinal_closed P cl) pre
    obtain ⟨b,f⟩ := gh_stage_ord_extension_inside bound free ext
    obtain ⟨a,ad,oa,p⟩ := (gh_stage_exists_ordinal_read Z tr P η b f).mp hit
    obtain ⟨c,cd,oc,hc,m⟩ := gh_steel_stage_ordinal_minimum Z P cl η oa ad p
    have least d (dc : M.mem d c) := m d dc (tr c cd d dc)
    have row : (η.push c).bound = Fin.cases c η.bound := funext (Fin.cases rfl (fun _ => rfl))
    refine ⟨η.push c,⟨η,c,ext,cd,oc,rfl⟩,row.symm ▸ hc,fun u ud Q => ?_⟩
    let ξ : Env M (k+n+1) := ⟨Fin.lastCases u η.bound,η.free⟩
    have ins : ∀ i, M.mem (ξ.bound i) D := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [ξ,Fin.lastCases_last] using ud
      · simpa only [ξ,Fin.lastCases_castSucc] using b j
    have rename a :
        Lr_env_d D ξ.free (P.rename Fin.castSucc) (Fin.cases a ξ.bound) ↔
          Lr_env_d D η.free P (Fin.cases a η.bound) := by
      let σ : Env M (k+n+2) := ⟨Fin.cases a ξ.bound,ξ.free⟩
      have eq : σ.bound ∘ Fin.castSucc = Fin.cases a η.bound := by
        have pad := pad_cons η.bound a u
        change (Fin.cases a (Fin.lastCases u η.bound)) ∘ Fin.castSucc = _
        rw [← pad]
        exact pad_row _ _
      exact (gh_steel_stage_rename D P Fin.castSucc σ).trans
        (Iff.of_eq (congrArg (Lr_env_d D η.free P) eq))
    refine (read u ud (ghStageChooseOrdinal_m (P.rename Fin.castSucc) Q)).trans ?_
    refine (gh_steel_choose_ordinal_at Z tr (P.rename Fin.castSucc) Q ξ ins f cd oc
      ((rename c).mpr hc) (fun d dc h => least d dc ((rename d).mp h))).trans ?_
    change Lr_env_d D η.free Q (Fin.cases c (Fin.lastCases u η.bound)) ↔
      Lr_env_d D (η.push c).free Q (Fin.lastCases u (η.push c).bound)
    rw [row]
    exact Iff.of_eq (congrArg (Lr_env_d D η.free Q) (pad_cons η.bound c u).symm)


/-- The source-style candidate formula χ names one B for every viable
ordinal tuple; membership in the selected B is read with no ordinal
parameters and an additional independently varying real point. -/
noncomputable def ghStageNamedMember_m {k n : Nat}
    (χ : Formula 1 (k+n+1)) : Formula 1 (k+1) :=
  ghStageTupleQuery_m n (.existsE χ)
    (.existsE (.conj (χ.rename Fin.castSucc) (.mem (.bound (Fin.last (k+n+1))) .newest)))

theorem gh_stage_named_member_closed {k n : Nat} (χ : Formula 1 (k+n+1)) (cl : χ.FreeClosed) :
    (ghStageNamedMember_m χ).FreeClosed :=
  gh_stage_tuple_query_closed _ _ cl
    ⟨(Definitional.Formula.freeClosed_rename _ _).mpr cl, rfl, rfl⟩

/-- The chosen tuple is used for the exact same named set B on every
input. Here χ already includes the actual witness test; one must
supply one viable fixed definition, not a different formula for each
real. -/
theorem gh_steel_stage_named_witness_pick (Z : M.Models ZF) {D : M.Domain} (tr : M.TransitiveSet D)
    {k n : Nat} (χ : Formula 1 (k+n+1)) (cl : χ.FreeClosed) (ρ : Env M k)
    (bound : ∀ i, M.mem (ρ.bound i) D) (free : ∀ i, M.mem (ρ.free i) D)
    (yes : ∃ τ, GhStageOrdExtension D ρ n τ ∧ ∃ B, M.mem B D ∧
      Lr_env_d D τ.free χ (Fin.cases B τ.bound))
    (unique : ∀ τ, GhStageOrdExtension D ρ n τ → ∀ B B', M.mem B D → M.mem B' D →
      Lr_env_d D τ.free χ (Fin.cases B τ.bound) → Lr_env_d D τ.free χ (Fin.cases B' τ.bound) → B = B') :
    ∃ τ B, GhStageOrdExtension D ρ n τ ∧ M.mem B D ∧ Lr_env_d D τ.free χ (Fin.cases B τ.bound) ∧
      ∀ u, M.mem u D →
        (Lr_env_d D ρ.free (ghStageNamedMember_m χ) (Fin.lastCases u ρ.bound) ↔ M.mem u B) := by
  obtain ⟨τ,ext,hit,read⟩ := gh_steel_stage_tuple_pick Z tr (.existsE χ) cl ρ bound free yes
  obtain ⟨B,bd,hB⟩ := hit
  refine ⟨τ,B,ext,bd,hB,fun u ud => (read u ud _).trans ?_⟩
  change (∃ b, M.mem b D ∧
    Lr_env_d D τ.free (χ.rename Fin.castSucc) (Fin.cases b (Fin.lastCases u τ.bound)) ∧
    M.mem ((Term.bound (Fin.last (k+n+1))).eval
      (⟨Fin.cases b (Fin.lastCases u τ.bound),τ.free⟩ : Env M (k+n+2))) b) ↔ M.mem u B
  have eq : Fin.last (k+n+1) = (Fin.last (k+n)).succ := rfl
  simp only [eq,Term.eval_bound,Fin.cases_succ,Fin.lastCases_last]
  have content b :
      Lr_env_d D τ.free (χ.rename Fin.castSucc) (Fin.cases b (Fin.lastCases u τ.bound)) ↔
        Lr_env_d D τ.free χ (Fin.cases b τ.bound) := by
    let σ : Env M (k+n+2) := ⟨Fin.cases b (Fin.lastCases u τ.bound),τ.free⟩
    have rows : σ.bound ∘ Fin.castSucc = Fin.cases b τ.bound := by
      change (Fin.cases b (Fin.lastCases u τ.bound)) ∘ Fin.castSucc = _
      rw [← pad_cons]
      exact pad_row _ _
    exact (gh_steel_stage_rename D χ Fin.castSucc σ).trans
      (Iff.of_eq (congrArg (Lr_env_d D τ.free χ) rows))
  constructor
  · rintro ⟨b,bD,h,ub⟩
    exact unique τ ext b B bD bd ((content b).mp h) hB ▸ ub
  · exact fun h => ⟨B,bd,(content B).mpr hB,h⟩

/-- Steel's fixed read is in the order A,C,u,x₀. Starting with a viable
fixed first-stage candidate definition χ over [A,C,x₀] and a finite
ordinal row, this theorem *constructs* ψ and the same set B. All
ordinal arguments have been removed, not moved to a hidden free slot. -/
theorem gh_steel_erase_fixed_ordinal_parameters (Z : M.Models ZF) {D A C x₀ : M.Domain}
    (tr : M.TransitiveSet D) (ha : M.mem A D) (hc : M.mem C D) (hx : M.mem x₀ D)
    {n : Nat} (χ : Formula 1 (3+n+1)) (cl : χ.FreeClosed)
    (yes : ∃ τ, GhStageOrdExtension D
      (⟨fun i => [A,C,x₀].get i,fun _ => A⟩ : Env M 3) n τ ∧
      ∃ B, M.mem B D ∧ Lr_env_d D τ.free χ (Fin.cases B τ.bound))
    (unique : ∀ τ, GhStageOrdExtension D
      (⟨fun i => [A,C,x₀].get i,fun _ => A⟩ : Env M 3) n τ → ∀ B B',
      M.mem B D → M.mem B' D →
      Lr_env_d D τ.free χ (Fin.cases B τ.bound) → Lr_env_d D τ.free χ (Fin.cases B' τ.bound) → B = B') :
    ∃ ψ : Formula 1 4, ψ.FreeClosed ∧
      ∃ τ B, GhStageOrdExtension D
        (⟨fun i => [A,C,x₀].get i,fun _ => A⟩ : Env M 3) n τ ∧
        M.mem B D ∧ Lr_env_d D τ.free χ (Fin.cases B τ.bound) ∧
        ∀ u, M.mem u D → (Lr_env_d D (fun _ => A) ψ (fun i => [A,C,u,x₀].get i) ↔ M.mem u B) := by
  let ρ : Env M 3 := ⟨fun i => [A,C,x₀].get i,fun _ => A⟩
  have bound : ∀ i, M.mem (ρ.bound i) D := Fin.cases ha (Fin.cases hc (Fin.cases hx (fun i => Fin.elim0 i)))
  obtain ⟨τ,B,ext,bD,hit,read⟩ := gh_steel_stage_named_witness_pick Z tr χ cl ρ bound (fun _ => ha) yes unique
  let swap : Fin 4 → Fin 4 := fun i => [0,1,3,2].get i
  let ψ := (ghStageNamedMember_m χ).rename swap
  refine ⟨ψ,(Definitional.Formula.freeClosed_rename _ _).mpr (gh_stage_named_member_closed χ cl),
    τ,B,ext,bD,hit,fun u ud => ?_⟩
  let η : Env M 4 := ⟨fun i => [A,C,u,x₀].get i,fun _ => A⟩
  have eq : η.bound ∘ swap = Fin.lastCases u ρ.bound :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))
  exact (gh_steel_stage_rename D (ghStageNamedMember_m χ) swap η).trans
    ((Iff.of_eq (congrArg (Lr_env_d D ρ.free (ghStageNamedMember_m χ)) eq)).trans (read u ud))

end UltimateL.Intro.RankMarker
