import UltimateL_PrelimReadback
import YesMetaZFC.SetTheory.CumulativeOmega

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
    {r : M.Domain → M.Domain → Prop} {A X θ α β : M.Domain}
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- Unordered pair closure of a limit rank. -/
theorem rank_pairs (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (a b : M.Domain) (ha : M.mem a A) (hb : M.mem b A) :
    ∃ p, M.mem p A ∧ Pair_d M p a b := by
  obtain ⟨s,hs⟩ := KP.exists_pair K a a
  obtain ⟨t,ht⟩ := KP.exists_pair K a b
  obtain ⟨p,hp⟩ := KP.exists_pair K s t
  have pair : KPair_d M p a b := ⟨s,t,fun x => by simpa only [or_self] using hs x,ht,hp⟩
  exact ⟨t, v_transitive_l I rank p (ZF.v_kpair_mem_l Z lim rank ha hb pair) _
      ((hp t).mpr (.inr rfl)), ht⟩

variable (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "J" => rt_pair_l (v_transitive_l I rank) ne (And.left Z) (rank_pairs Z rank lim)

/-- Both directions: any hypothetical bijection witnessing failure of
cardinality already has small enough rank to belong to this segment. -/
theorem rank_cardinal_iff (κ : (N).Domain) :
    (N).IsCardinal J κ ↔ M.IsCardinal I κ.val := by
  have tr := v_transitive_l I rank
  refine ⟨fun h => ?_, rt_cardinal_l tr ne Z.1 (KP.exists_pair K) _ κ⟩
  have ord := (rt_ordinal_iff_l tr ne K κ).mp h.1
  refine ⟨ord, ?_⟩
  rintro x hx ⟨f,hf⟩
  have fx : M.mem f A := by
    apply v_relation_mem_l I rank lim κ.property
    intro p hp
    obtain ⟨a,ha,b,hb,pair⟩ := (fn0_of_function_l K hf.1.1).1 p hp
    exact ⟨a,ord.transitive x hx _ ha,b,hb,pair⟩
  exact h.2 ⟨x,tr _ κ.property _ hx⟩ hx
    ⟨⟨f,fx⟩,(rt_bijection_l tr ne Z.1 (KP.exists_pair K) (rank_pairs Z rank lim)
      ⟨f,fx⟩ ⟨x,tr _ κ.property _ hx⟩ κ).mpr hf⟩

/-- A successor cardinal that occurs in the segment is computed there
correctly, even without assuming that the segment satisfies ZF. -/
theorem rank_cardinal_successor (ha : M.mem α A) (hb : M.mem β A)
    (cs : M.IsCardinalSuccessor I β α) :
    (N).IsCardinalSuccessor J ⟨β,hb⟩ ⟨α,ha⟩ := by
  refine ⟨(rank_cardinal_iff Z rank lim ne _).mpr cs.1,cs.2.1,?_⟩
  intro z card lt
  rcases cs.2.2 _ ((rank_cardinal_iff Z rank lim ne z).mp card) lt with e|l
  · exact .inl (Subtype.ext e)
  · exact .inr l

include rank lim in
/-- Closure under the true cardinal successor, whenever the ambient
limit rank contains it. -/
theorem Elem.cardinal_successor (el : Elem M r A X) (ha : M.mem α X)
    (hb : M.mem β A) (cs : M.IsCardinalSuccessor I β α) : M.mem β X := by
  let ne' : Nonempty {x // M.mem x A} := ⟨⟨β,hb⟩⟩
  let m := rt_model_l A ne'
  let j := rt_pair_l (v_transitive_l I rank) ne' Z.1 (rank_pairs Z rank lim)
  let a : m.Domain := ⟨α,el.1 _ ha⟩
  let b : m.Domain := ⟨β,hb⟩
  let ρ : Env m 1 := ⟨fun _ => a,fun _ => a⟩
  let φ : Formula 1 2 := Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1)
  have read (x : m.Domain) :
      Formula.satisfies (ρ.push x) φ ↔ m.IsCardinalSuccessor j x a :=
    Formula.satisfies_isCardinalSuccessor_iff j
      (rt_model_ext_l Z.1 (v_transitive_l I rank) ne') (ρ.push x) .newest (.bound 1)
  have good : m.IsCardinalSuccessor j b a :=
    rank_cardinal_successor Z rank lim ne' (el.1 _ ha) hb cs
  obtain ⟨x,hx,truth⟩ := el.witness (rt_presents ne') φ
    (by simp -implicitDefEqProofs [φ]) ρ (fun _ => ha) ⟨b,(read b).mpr good⟩
  have tx := (read x).mp truth
  rcases good.2.2 x tx.1 tx.2.1 with eq|lt
  · rw [← eq] at hx
    exact hx
  rcases tx.2.2 b good.1 good.2.1 with eq|gt
  · rw [eq] at hx
    exact hx
  exact (KP.mem_irrefl_d K β (cs.1.1.transitive x.val gt β lt)).elim

namespace Parameters
variable {a : Parameters M}

/-- The two successor cardinals are not among the named constants.
Nevertheless each member of the small forcing contains both. -/
theorem LowCond.successors (h : a.LowCond I X) (d : a.RankData I) :
    M.mem a.lamPlus X ∧ M.mem a.lamPlusPlus X := by
  obtain ⟨lt,limit⟩ := add_omega_limit I Z d.towerData.omega d.lamSuccSucc.1.1 d.lowSum
  have top := ZF.v_ordinal_mem_l I Z d.lowRank lt
  have mid := (v_transitive_l I d.lowRank) _ top _ d.lamSuccSucc.2.1
  have base := h.2.1 a.lam (by simp [lowNames])
  have m := h.1.cardinal_successor Z d.lowRank limit base mid d.lamSucc
  exact ⟨m,h.1.cardinal_successor Z d.lowRank limit m top d.lamSuccSucc⟩

theorem HighCond.successors (h : a.HighCond I X) (d : a.RankData I) :
    M.mem a.lamPlus X ∧ M.mem a.lamPlusPlus X := by
  obtain ⟨T,t,l,_⟩ := h.project_exists d Z
  obtain ⟨p,q⟩ := l.successors Z d
  exact ⟨((t _).mp p).1,((t _).mp q).1⟩

end Parameters
end UltimateL.Prelim
