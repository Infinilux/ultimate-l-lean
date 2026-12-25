import UltimateL_WoodinIssue30DigitPoint
/-!
# Steel 6.5: a single bounded generic reads every coordinate of a given representative

We never choose a bound separately for each natural number. The stage
only depends on a bound for the original domain of the representative.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


namespace TraceStages
variable (s : TraceStages C w Λ V b X π K)

structure Stage (s : TraceStages C w Λ V b X π K) where
  height : N.Domain
  level : N.Domain
  Q : N.Domain
  R : N.Domain
  below : N.mem height s.l
  woodin : StageWoodin K height
  rank : V_d J₀ height level
  order : TrueOrder K s.n level Q R
  low : N.mem s.u level
  generic : Generic_d N Q R Q (fun c => TraceFilter C w V X π c ∧ N.mem c Q)

theorem Stage.actual {s : TraceStages C w Λ V b X π K} (t : Stage s)
    (f : MapOn X Φ π) (q : OnStages Φ) :
    SuccessorWoodin C (π t.height) ∧ V_d I (π t.height) (π t.level) := by
  obtain ⟨succ,rank,_⟩ := (q.dense (C:=C) f K s.n t.height t.level t.Q).mp
    ⟨t.woodin,t.rank,fun _ h => (t.order.carrier _).mp h,t.order.self_dense⟩
  exact ⟨succ,rank⟩

theorem Stage.contains {s : TraceStages C w Λ V b X π K} (t : Stage s)
    (f : MapOn X Φ π) (q : OnStages Φ) (r : N.Domain) (h : TraceFilter C w V X π r) :
    N.mem r t.Q ↔ M.mem (π r) (π t.level) := by
  have h' := q.cond (C:=C) f K s.n t.level r
  rw [s.parameters.1] at h'
  exact (t.order.carrier r).trans (h'.trans ⟨fun c => c.1.1,fun hr =>
    ⟨⟨hr,h.2.1.1.2⟩,h.2.1.2⟩⟩)

theorem above (p : Prepared C w Λ V θ H b χ L B X)
    (f : MapOn X Φ π) (q : OnStages Φ)
    (r : N.Domain) (h : TraceFilter C w V X π r) :
    ∃ t : Stage s, N.mem r t.Q := by
  have qb : ∀ v ∈ asks bounds, v ∈ Φ := fun v hv => q.atoms.filters v (by simp [filterQuestions,hv])
  have rv := h.2.1.1.1
  obtain ⟨γ,W,gl,gx,rk,_,_,rw,_⟩ := p.common_rank f qb h.1 h.1 rv rv
  obtain ⟨i,rfl⟩ := (f.range γ).mp gx
  have il := (f.mem i s.l).mpr (s.parameters.2.1.symm ▸ gl)
  obtain ⟨d,dl,id,wd,allW⟩ := s.cofinal i il
  obtain ⟨U,Q,R,rank,ord,gen⟩ := s.below d dl wd
  let t : Stage s := ⟨d,U,Q,R,dl,wd,rank,ord,allW U rank,gen (allW U rank)⟩
  refine ⟨t,(t.contains f q r h).mpr ?_⟩
  have rkt := (t.actual f q).2
  exact v_subset_mem_l I rkt (ZF.v_mem_l I Z rk rkt ((f.mem i d).mp id)) rw

theorem digit_iff (p : Prepared C w Λ V θ H b χ L B X)
    (f : MapOn X Φ π) (q : OnStages Φ) (digit : ∀ c ∈ digitQuestions, c ∈ Φ)
    (r : Rep C w V X π K) (v : Value r x) (t : Stage s) (rq : N.mem r.condition t.Q)
    (i j : N.Domain) :
    Rd_entry_d (M:=M) (π i) (π j) x ↔
      ∃ c, TraceFilter C w V X π c ∧ N.mem c t.Q ∧ Ct_real_dec_d J₀ r i j c := by
  have lift := q.atoms.lift f r
  have dec := f.decide (C:=C) (digit _ (List.mem_cons_self ..)) K r i j
  constructor
  · intro ij
    obtain ⟨d,sel,sub,ok⟩ := p.write_digit f q.atoms digit lift v (f.in_range i) (f.in_range j) ij
    obtain ⟨c,rfl⟩ := (f.range d).mp sel.1
    have ar := (t.contains f q _ r.generic).mp rq
    have cc := v_subset_mem_l I (t.actual f q).2 ar sub
    exact ⟨c,sel,(t.contains f q _ sel).mpr cc,(dec c).mpr ok⟩
  · rintro ⟨c,g,_,ok⟩
    exact lift.read_digit v g ((dec c).mp ok)

end TraceStages
#print axioms TraceStages.above
#print axioms TraceStages.digit_iff
end UltimateL.Intro.WeakCollapse.Steel66
