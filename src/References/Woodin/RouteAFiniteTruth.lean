import RouteARunHull
import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.Collapse.Transport
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
/- Literal generic finite-family Tarski–Vaught source from 5c157e
GHLocalFiniteHull. The new moving-run witness adapter follows below. -/
noncomputable def ghPureQueries {n} (φ : Formula 1 n) (cl : φ.FreeClosed) : Lr_family :=
  lr_queries_l (pure_raise_m (source_core_l φ)) (pure_raise_closed_l _ (source_core_closed_l φ cl))

noncomputable def ghDiffQuery : UnarySchema 2 :=
  ⟨closedₛ .neg (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))⟩

variable {H C : M.Domain}
variable (hc : M.MemberSubset H C)
variable (hn : Nonempty {y // M.mem y H}) (cn : Nonempty {y // M.mem y C})
local_alias "L" => rt_model_l H hn
local_alias "N" => rt_model_l C cn

noncomputable def ghHullInc : L.Domain → N.Domain := fun x => ⟨x.val,hc x.val x.property⟩

/-- A finite query family; each witness is read in the actual upper set C.
Neither an ambient truth predicate nor all-formula elementarity is a field. -/
def GhHullQueries (Q : Lr_family) : Prop :=
  ∀ q ∈ Q, ∀ ρ : Env L q.1,
    (∃ y : N.Domain, q.2.denote (image_env_l (ghHullInc hc hn cn) ρ) y) →
    ∃ a : L.Domain, q.2.denote (image_env_l (ghHullInc hc hn cn) ρ) (ghHullInc hc hn cn a)

set_option maxHeartbeats 1700000 in
private theorem localFragmentCore {n} (φ : Formula 0 n) (cl : φ.FreeClosed)
    (witness : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)))
    (ρ : Env L n) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (image_env_l (ghHullInc hc hn cn) ρ) φ := by
  let inc := ghHullInc hc hn cn
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl <;>
    simp only [Definitional.Semantics.satisfies]
  case mem s t =>
    simp only [eval_image_env_l]
    rfl
  case atom r h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact not_congr (ih cl witness ρ)
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    have left := ih cl.1 (fun q hq => witness q (List.mem_append_left _ hq)) ρ
    have right := jh cl.2 (fun q hq => witness q (List.mem_append_right _ hq)) ρ
    first | exact and_congr left right | exact or_congr left right |
      exact imp_congr left right | exact iff_congr left right
  case existsE φ ih =>
    let q : UnarySchema _ := ⟨closedₛ[pure_raise_closed_l φ cl] (pure_raise_m φ)⟩
    have save := witness ⟨_,q⟩ (List.mem_cons_self ..) ρ
    have keep : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)) :=
      fun q hq => witness q (List.mem_cons_of_mem _ hq)
    have at' (a : L.Domain) := ih cl keep (ρ.push a)
    simp only [image_env_push_l] at at'
    have read (y : N.Domain) : q.denote (image_env_l inc ρ) y ↔
        Definitional.Semantics.satisfies Semantics.interpretation ((image_env_l inc ρ).push y) φ :=
      (UnarySchema.read_open _ (pure_raise_closed_l φ cl) _ y).trans (pure_raise_sat_l φ _)
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨inc a,(at' a).mp ha⟩
    · rintro ⟨y,hy⟩
      obtain ⟨a,ha⟩ := save ⟨y,(read y).mpr hy⟩
      exact ⟨a,(at' a).mpr ((read (inc a)).mp ha)⟩
  case forallE φ ih =>
    let q : UnarySchema _ := ⟨closedₛ[pure_raise_closed_l φ cl] (pure_raise_m φ)⟩
    have save := witness ⟨_,q.neg⟩ (List.mem_cons_self ..) ρ
    have keep : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)) :=
      fun q hq => witness q (List.mem_cons_of_mem _ hq)
    have at' (a : L.Domain) := ih cl keep (ρ.push a)
    simp only [image_env_push_l] at at'
    have read (y : N.Domain) : q.neg.denote (image_env_l inc ρ) y ↔
        ¬ Definitional.Semantics.satisfies Semantics.interpretation ((image_env_l inc ρ).push y) φ :=
      (UnarySchema.denote_neg q _ y).trans (not_congr
        ((UnarySchema.read_open _ (pure_raise_closed_l φ cl) _ y).trans (pure_raise_sat_l φ _)))
    constructor
    · intro all y
      apply Classical.byContradiction
      intro hy
      obtain ⟨a,ha⟩ := save ⟨y,(read y).mpr hy⟩
      exact (read (inc a)).mp ha ((at' a).mp (all a))
    · intro h a
      exact (at' a).mpr (h (inc a))

theorem gh_local_fragment_agreement {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (witness : GhHullQueries hc hn cn (ghPureQueries φ cl)) (ρ : Env L n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (ghHullInc hc hn cn) ρ) φ :=
  (source_core_sat_l φ ρ).symm.trans ((localFragmentCore hc hn cn (source_core_l φ)
    (source_core_closed_l φ cl) witness ρ).trans (source_core_sat_l φ _))

include Z in
theorem gh_local_fragment_extensional (tc : M.TransitiveSet C)
    (witness : GhHullQueries hc hn cn [⟨2,ghDiffQuery⟩]) : Mc_ext_d H := by
  intro a ah b bh same
  let u : L.Domain := ⟨a,ah⟩
  let v : L.Domain := ⟨b,bh⟩
  let ρ : Env L 2 := ⟨fun i => [u,v].get i,fun _ => u⟩
  have read (z : N.Domain) : ghDiffQuery.denote (image_env_l (ghHullInc hc hn cn) ρ) z ↔
      ¬ (M.mem z.val a ↔ M.mem z.val b) := by
    simp only [ghDiffQuery,schema_read,Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff]
    rfl
  apply Z.1.eq_of_same_members a b
  intro z
  by_cases zc : M.mem z C
  · apply Classical.byContradiction
    intro h
    obtain ⟨e,he⟩ := witness ⟨2,ghDiffQuery⟩ (List.mem_singleton_self ..) ρ
      ⟨⟨z,zc⟩,(read ⟨z,zc⟩).mpr h⟩
    exact (read (ghHullInc hc hn cn e)).mp he (same e.val e.property)
  · exact iff_of_false (fun h => zc (tc a (hc a ah) z h)) (fun h => zc (tc b (hc b bh) z h))

include Z in
private theorem hull_tuple_mem {H : M.Domain}
    (pair : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    {n : Nat} (v : Fin (n+1) → M.Domain) (inside : ∀ i, M.mem (v i) H) :
    ∃ t, M.mem t H ∧ Rt_tuple_d v t := by
  induction n with
  | zero => exact ⟨v 0,inside 0,rfl⟩
  | succ n ih =>
    obtain ⟨t,th,h⟩ := ih (fun i => v i.succ) (fun i => inside i.succ)
    obtain ⟨p,pp⟩ := J.total (v 0) t
    exact ⟨p,pair p (v 0) t (inside 0) th pp,t,pp,h⟩


section Moving
include Z
variable {W H C w T R : M.Domain}
variable (wn : Nonempty {x // M.mem x W}) (cn' : Nonempty {x // M.mem x C})
variable (inter : ∀ y, M.mem y W ↔ M.mem y H ∧ M.mem y C)
local_alias "WC" => (fun x (h : M.mem x W) => ((inter x).mp h).2)

/-- Finish the finite Tarski–Vaught condition from the verified effects
of a moving run. Crucially needs only pair closure of H. Neither truth
in H nor true rud closure of H is assumed. -/
theorem moving_cell_queries {Φ : Lr_family} (rudC : Rd_closed_d C)
    (pairH : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    (apps : ∀ G, Recurrent w T G → ∀ x r a y, M.mem x H → M.mem r R →
      KPair_d M a x r → Rd_entry_d a y G → M.mem y H)
    (stock : ∀ q ∈ Φ, ∃ G, Recurrent w T G ∧ Responds (R := R) cn' q.2 G) :
    GhHullQueries WC wn cn' Φ := by
  intro q hq ρ yes
  obtain ⟨G,rec,resp⟩ := stock q hq
  obtain ⟨pad⟩ := wn
  let e := ghHullInc WC ⟨pad⟩ cn'
  let η := image_env_l e ρ
  let v : Fin (q.1+1) → (rt_model_l C cn').Domain := Fin.lastCases (e pad) η.bound
  have args j : v j.castSucc = η.bound j := Fin.lastCases_castSucc ..
  have vh : ∀ j, M.mem (v j).val H := by
    apply Fin.lastCases
    · rw [show v (Fin.last q.1) = e pad from Fin.lastCases_last ..]
      exact ((inter _).mp pad.property).1
    · intro k; rw [args k]; exact ((inter _).mp (ρ.bound k).property).1
  obtain ⟨t,th,tp⟩ := hull_tuple_mem Z pairH (fun i => (v i).val) vh
  obtain ⟨t',tc,tp'⟩ := InnerModel.rt_tuple_closed_l K rudC (fun i => (v i).val) (fun i => (v i).property)
  have teq := rt_tuple_unique_l K.1 tp tp'
  obtain ⟨r,a,y,rr,pa,ay,truth⟩ := resp η v t (teq ▸ tc) args tp yes
  exact ⟨⟨y.val,(inter _).mpr ⟨apps G rec t r a y.val th rr pa ay,y.property⟩⟩,truth⟩

/-- Both positive and negative truth for this ACTUAL selected formula;
all witnesses came from recurrent local response graphs. -/
theorem moving_cell_agreement {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (rudC : Rd_closed_d C)
    (pairH : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    (apps : ∀ G, Recurrent w T G → ∀ x r a y, M.mem x H → M.mem r R →
      KPair_d M a x r → Rd_entry_d a y G → M.mem y H)
    (stock : ∀ q ∈ ghPureQueries φ cl, ∃ G, Recurrent w T G ∧ Responds (R := R) cn' q.2 G)
    (ρ : Env (rt_model_l W wn) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (ghHullInc WC wn cn') ρ) φ :=
  gh_local_fragment_agreement WC wn cn' φ cl
    (moving_cell_queries Z wn cn' inter rudC pairH apps stock) ρ

#print axioms moving_cell_queries
#print axioms moving_cell_agreement
end Moving
end UltimateL.RouteA
