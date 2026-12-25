import UltimateL_WoodinIssue30CaptureSearch
/-!
# Steel 6.7: take the actual union at an arbitrary countable stage
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}

variable {C} {s i j e p q r : M.Domain}
namespace Trail
variable (run : Trail C w A U H X s i)
include run

theorem graph :
    ∃ F B, M.IsSetFunctionFromTo I F i B ∧
      (∀ Y, M.mem Y B ↔ ∃ j δ, Row C s j δ Y) ∧
      (∀ j δ Y, Row C s j δ Y → M.PairMember I j Y F) := by
  let φ : BinarySchema 1 := ⟨closedₛ .existsE
    (row_m (.bound 3) (.bound 2) .newest (.bound 1))⟩
  let ρ : Env M 1 := ⟨fun _ => s,fun _ => s⟩
  have read j y : φ.denote ρ j y ↔ ∃ δ, Row C s j δ y := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,row_sat_l C];rfl
  obtain ⟨_,F,fn,choice⟩ := ZFC.collect_choice_l I C φ ρ i (by
    intro j hj
    obtain ⟨δ,Y,hy⟩ := run.lookup hj
    exact ⟨Y,(read j Y).mpr ⟨δ,hy⟩⟩)
  obtainₛ B, range := ⟪ranₛ(F)⟫ using I via fn.1, fn.2.1
  have hit j δ Y (r : Row C s j δ Y) : M.PairMember I j Y F := by
    obtain ⟨W,_,e⟩ := fn.2.2 j (run.stage r)
    obtain ⟨ε,t⟩ := (read j W).mp (choice j W e)
    exact (run.unique t r).2 ▸ e
  refine ⟨F,B,⟨fn.1,fn.2.1,?_⟩,?_,hit⟩
  · intro j hj
    obtain ⟨Y,_,e⟩ := fn.2.2 j hj
    exact ⟨Y,(range Y).mpr ⟨j,e⟩,e⟩
  · intro Y
    apply (range Y).trans
    exact ⟨fun ⟨j,e⟩ => ⟨j,(read j Y).mp (choice j Y e)⟩,
      fun ⟨j,δ,r⟩ => ⟨j,hit j δ Y r⟩⟩

theorem compare (r : Row C s j δ Y) (t : Row C s e ε W) :
    (M.MemberSubset W Y ∧ (j=e ∨ M.mem e j)) ∨
      (M.MemberSubset Y W ∧ M.mem j e) := by
  rcases run.1.1.wellOrder.linear.compare e (run.stage t) j (run.stage r) with eq|lt|gt
  · have h := Z.1.eq_of_same_members e j eq
    subst e
    obtain ⟨rfl,rfl⟩ := run.unique r t
    exact .inl ⟨fun _ h => h,.inl rfl⟩
  · exact .inl ⟨((run.row r).2.2 e ε W lt t).2.1,.inr lt⟩
  · exact .inr ⟨((run.row t).2.2 j δ Y gt r).2.1,gt⟩

theorem limit (hw : M.IsOmega w) (ex : Bh_elem_d I w H X)
    (cx : M.CardinalLessOrEqual I X w) (ci : M.CardinalLessOrEqual I i w) :
    ∃ L, Bh_elem_d I w H L ∧ M.CardinalLessOrEqual I L w ∧
      ∀ z, M.mem z L ↔ M.mem z X ∨ ∃ j δ Y, Row C s j δ Y ∧ M.mem z Y := by
  classical
  by_cases ne : ∃ j, M.mem j i
  · obtain ⟨j,hj⟩ := ne
    obtain ⟨δ,Y,r⟩ := run.lookup hj
    obtain ⟨F,B,fn,range,hit⟩ := run.graph
    obtainₛ L, union := ⟪⋃B⟫
    obtain ⟨inv,invert,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal
      Z I run.1.1 fn (by
        intro W bw
        obtain ⟨e,ε,t⟩ := (range W).mp bw
        exact ⟨e,run.stage t,hit e ε W t⟩)
    obtain ⟨g,hg⟩ := ci
    have small := ZF.exists_compositionInjection Z I invert hg
    have count := ZFC.countable_union_l I C hw small union (by
      intro W bw
      obtain ⟨e,ε,t⟩ := (range W).mp bw
      exact (run.row t).1.2.2.1)
    obtain ⟨c,R,d,S,model,_,_⟩ := ex
    obtain ⟨d',S',sub,el⟩ := mh_elementary_union_l I Z hw model.1
      ⟨Y,(range Y).mpr ⟨j,δ,r⟩⟩ union (by
        intro W P bw bp
        obtain ⟨e,ε,t⟩ := (range W).mp bw
        obtain ⟨k,κ,v⟩ := (range P).mp bp
        rcases run.compare t v with h|h
        · exact ⟨W,bw,fun _ hz => hz,h.1⟩
        · exact ⟨P,bp,h.1,fun _ hz => hz⟩) (by
        intro W bw
        obtain ⟨e,ε,t⟩ := (range W).mp bw
        obtain ⟨c',R',a,D,m',h,el⟩ := (run.row t).1.2.1
        obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 m' model
        exact ⟨a,D,h,el⟩)
    refine ⟨L,⟨c,R,d',S',model,sub,el⟩,count,fun z => (union z).trans ?_⟩
    constructor
    · rintro ⟨W,bw,hz⟩
      obtain ⟨e,ε,t⟩ := (range W).mp bw
      exact .inr ⟨e,ε,W,t,hz⟩
    · rintro (zx|⟨e,ε,W,t,hz⟩)
      · exact ⟨Y,(range Y).mpr ⟨j,δ,r⟩,(run.row r).1.2.2.2.1 z zx⟩
      · exact ⟨W,(range W).mpr ⟨e,ε,t⟩,hz⟩
  · refine ⟨X,ex,cx,fun z => ⟨Or.inl,?_⟩⟩
    rintro (hz|⟨j,δ,Y,r,_⟩)
    · exact hz
    · exact False.elim (ne ⟨j,run.stage r⟩)

end Trail
#print axioms Trail.limit
end UltimateL.Intro.WeakCollapse.Steel67
