import UltimateL_FiniteGeneric

/-! # Realization and completeness of the finite matching test

A generic obtained from an extending system computes every recorded
value correctly. Conversely, any generic realizing a requested value
induces a system. This equivalence alone is not an existence result for
any specific stationary tower.
-/
namespace UltimateL.Sealing.FiniteComparison
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
universe u
variable {M D : Structure.{u}} {P U : M.Domain}
    (Z : M.Models ZF) (wf : WellFounded M.mem) (wfD : WellFounded D.mem)
    (ord : Cond_order_d M P U P)
    {good : State M D → Prop} (sys : System P U good)
    {x : Nat → State M D} (run : Run P U good x)
local_alias "H" => accept P U x
local_alias "E" => extension_l M Z P U P H
local_alias "wfE" => forcing_wf Z wf ord (run.generic ord sys)

/-- Inducting on the target set (not on a purported enumeration of
names) proves exact equality in the small-graph universe. -/
theorem Run.equality {τ : M.Domain} {A : D.Domain} (h : record x τ A)
    {a : E.Domain} (q : Qval_d M P U P H τ a) :
    ground_map_l E wfE a = ground_map_l D wfD A := by
  induction A using wfD.induction generalizing τ a with
  | h A ih =>
    apply SG_set.ext
    intro z
    rw [ground_map_full_l,ground_map_full_l]
    constructor
    · rintro ⟨b,bm,rfl⟩
      obtain ⟨σ,r,entry,acc,qb⟩ := (qval_mem_l ord Z (run.generic ord sys) q).mp bm
      obtain ⟨B,Bm,pair⟩ := run.back ord sys h entry acc
      exact ⟨B,Bm,(ih B Bm pair qb).symm⟩
    · rintro ⟨B,Bm,rfl⟩
      obtain ⟨σ,r,entry,acc,pair⟩ := run.forth ord sys h Bm
      obtain ⟨b,qb⟩ := name_value_l (R:=U) (z:=P) (U:=H) (run.typed sys pair)
      exact ⟨b,(qval_mem_l ord Z (run.generic ord sys) q).mpr ⟨σ,r,entry,acc,qb⟩,
        ih B Bm pair qb⟩

include sys in
/-- For each finite start table, realize *all* its entries by the
same generic. -/
theorem System.realize (enum : ∃ e : Nat → M.Domain, Function.Surjective e)
    (enumD : ∃ d : Nat → D.Domain, Function.Surjective d)
    {s : State M D} (hs : good s) :
    ∃ G : M.Domain → Prop, ∃ g : Generic_d M P U P G, G s.1 ∧
      ∀ τ A, (τ,A) ∈ s.2 → ∃ a, Qval_d M P U P G τ a ∧
        ground_map_l (extension_l M Z P U P G) (forcing_wf Z wf ord g) a =
          ground_map_l D wfD A := by
  obtain ⟨e,onto⟩ := enum
  obtain ⟨d,allD⟩ := enumD
  obtain ⟨x,rfl,run⟩ := sys.run ord e onto d allD hs
  refine ⟨_,run.generic ord sys,run.accepts ord sys 0,fun τ A h => ?_⟩
  obtain ⟨a,q⟩ := name_value_l (R:=U) (z:=P) (U:=accept P U x) (sys.typed _ hs _ _ h)
  exact ⟨a,q,run.equality Z wf wfD ord sys ⟨0,h⟩ q⟩

variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "V" => extension_l M Z P U P G
local_alias "wfV" => forcing_wf Z wf ord g

/-- Completeness witness: restrict the given valuation to finite lists. -/
def valid (s : State M D) :=
  G s.1 ∧ ∀ τ A, (τ,A) ∈ s.2 → ∃ a, Qval_d M P U P G τ a ∧
    ground_map_l V wfV a = ground_map_l D wfD A

theorem valid_system : System P U (valid Z wf wfD ord g) := by
  refine ⟨fun s h => g.proper s.1 h.1,?_,?_,?_,?_⟩
  · intro s h τ A mem
    obtain ⟨a,q,_⟩ := h.2 τ A mem
    exact qval_name_l q
  · intro s h F dense
    obtain ⟨p,hp,mem,le⟩ := Generic_d.meets_below_l Z ord g h.1 dense
    exact ⟨(p,s.2),⟨hp,h.2⟩,⟨⟨(g.proper p hp).1,(g.proper p hp).2,le⟩,fun _ a => a⟩,mem⟩
  · intro s h τ A mem B bm
    obtain ⟨a,q,eq⟩ := h.2 τ A mem
    have m : ground_map_l D wfD B ∈ ground_map_l V wfV a :=
      eq.symm ▸ (ground_map_full_l D wfD A _).mpr ⟨B,bm,rfl⟩
    obtain ⟨b,ba,eqb⟩ := (ground_map_full_l V wfV a _).mp m
    obtain ⟨σ,r,entry,hr,qb⟩ := (qval_mem_l ord Z g q).mp ba
    obtain ⟨p,hp,le,below⟩ := g.directed s.1 r h.1 hr
    refine ⟨(p,(σ,B)::s.2),⟨hp,?_⟩,⟨⟨(g.proper p hp).1,(g.proper p hp).2,le⟩,
      fun _ m => List.mem_cons_of_mem _ m⟩,σ,r,entry,below,List.mem_cons_self⟩
    intro t C pair
    rcases List.mem_cons.mp pair with eq' | old
    · cases eq'
      exact ⟨b,qb,eqb⟩
    · exact h.2 _ _ old
  · intro s h τ A mem σ r entry below
    obtain ⟨a,q,eq⟩ := h.2 τ A mem
    obtain ⟨name,pr⟩ := name_entry_l M (qval_name_l q) entry
    obtain ⟨b,qb⟩ := name_value_l (R:=U) (z:=P) (U:=G) name
    have ba : V.mem b a := (qval_mem_l ord Z g q).mpr ⟨σ,r,entry,g.upward _ _ h.1 pr below,qb⟩
    have m : ground_map_l V wfV b ∈ ground_map_l D wfD A :=
      eq ▸ (ground_map_full_l V wfV a _).mpr ⟨b,ba,rfl⟩
    obtain ⟨B,bm,eqb⟩ := (ground_map_full_l D wfD A _).mp m
    refine ⟨(s.1,(σ,B)::s.2),⟨h.1,?_⟩,⟨below_refl_l ord (g.proper _ h.1).1 (g.proper _ h.1).2,
      fun _ m => List.mem_cons_of_mem _ m⟩,B,bm,List.mem_cons_self⟩
    intro t C pair
    rcases List.mem_cons.mp pair with eq' | old
    · cases eq'
      exact ⟨b,qb,eqb.symm⟩
    · exact h.2 _ _ old

/-- Exact test using only density and extension obligations on finite
tables. Countability is needed only from left to right. -/
theorem realizable_iff (enum : ∃ e : Nat → M.Domain, Function.Surjective e)
    (enumD : ∃ d : Nat → D.Domain, Function.Surjective d) (s : State M D) :
    (∃ test, System P U test ∧ test s) ↔
    ∃ G : M.Domain → Prop, ∃ g : Generic_d M P U P G, valid Z wf wfD ord g s := by
  constructor
  · rintro ⟨test,system,hs⟩
    exact system.realize Z wf wfD ord enum enumD hs
  · rintro ⟨G,g,hs⟩
    exact ⟨_,valid_system Z wf wfD ord g,hs⟩

end UltimateL.Sealing.FiniteComparison
