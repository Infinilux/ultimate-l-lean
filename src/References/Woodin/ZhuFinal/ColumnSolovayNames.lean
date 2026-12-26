import ColumnSolovayChartRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}}

theorem chartVector_pack (n : Fin 8 → M.Domain) (v : Fin 5 → M.Domain) :
    chartVector n v =
      Fin.cases (n 0) (Fin.cases (n 1) (Fin.cases (n 2) (Fin.cases (n 3)
        (Fin.cases (n 4) (Fin.cases (n 5) (Fin.cases (n 6) (Fin.cases (n 7) v))))))) := by
  funext i
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl ?_))))))) i
  intro k
  change chartVector n v k.succ.succ.succ.succ.succ.succ.succ.succ = v k
  rw [show k.succ.succ.succ.succ.succ.succ.succ.succ=litSlots k from Fin.ext (by simp [litSlots]; omega)]
  exact chartVector_literal n v k

theorem names_read (E R : M.Domain) (v : Fin 5 → M.Domain) (ψ : Rt_form_m 3) (sign : Bool) :
    Rt_truth_d E R (chartNames ψ sign) v ↔
      ∃ n : Fin 8 → M.Domain, (∀ i,M.mem (n i) R) ∧
        Rt_truth_d E R (chartBody ψ sign) (chartVector n v) := by
  rw [chartNames_read]
  constructor
  · rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7,h0,h1,h2,h3,h4,h5,h6,h7,body⟩
    refine ⟨fun i=>[a0,a1,a2,a3,a4,a5,a6,a7].get i,?_,?_⟩
    · exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3
        (Fin.cases h4 (Fin.cases h5 (Fin.cases h6 (Fin.cases h7 (fun i=>i.elim0))))))))
    · rw [chartVector_pack]
      exact body
  · rintro ⟨n,hn,body⟩
    rw [chartVector_pack] at body
    exact ⟨n 0,n 1,n 2,n 3,n 4,n 5,n 6,n 7,hn 0,hn 1,hn 2,hn 3,
      hn 4,hn 5,hn 6,hn 7,body⟩
#print axioms names_read
end EmptyBasis
end UltimateL.Intro.RankMarker
