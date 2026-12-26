import ColumnPresentedGraphFormula
import PresentedWellOrderCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def VpSmall.rename : {n m n' m' : Nat}→VpSmall n m→(Fin n→Fin n')→(Fin m→Fin m')→VpSmall n' m'
  | _,_,_,_,.eq i j,f,_=>.eq (f i) (f j)
  | _,_,_,_,.bit p i j,f,g=>.bit (g p) (f i) (f j)
  | _,_,_,_,.neg φ,f,g=>.neg (φ.rename f g)
  | _,_,_,_,.and φ ψ,f,g=>.and (φ.rename f g) (ψ.rename f g)
  | _,_,_,_,.exO φ,f,g=>.exO (φ.rename (Fin.cases 0 fun i=>(f i).succ) g)
  | _,_,_,_,.exR φ,f,g=>.exR (φ.rename f (Fin.cases 0 fun i=>(g i).succ))

theorem vp_small_rename_native {η X : M.Domain} {n m n' m'} (φ : VpSmall n m)
    (f : Fin n→Fin n') (g : Fin m→Fin m') (a : Fin n'→M.Domain) (b : Fin m'→M.Domain) :
    (φ.rename f g).nativeTruth η X a b↔φ.nativeTruth η X (a∘f) (b∘g) := by
  induction φ generalizing n' m' with
  | eq i j => rfl
  | bit p i j => rfl
  | neg φ ih => exact not_congr (ih f g a b)
  | and φ ψ ih jh => exact and_congr (ih f g a b) (jh f g a b)
  | exO φ ih =>
    refine exists_congr fun u=>and_congr_right fun uh=>?_
    have eq :(Fin.cases u a)∘(Fin.cases 0 fun i=>(f i).succ)=Fin.cases u (a∘f) := by
      apply funext
      intro i
      cases i using Fin.cases <;> rfl
    exact (ih _ _ _ _).trans (Iff.of_eq (congrArg (fun x=>φ.nativeTruth η X x (b∘g)) eq))
  | exR φ ih =>
    refine exists_congr fun u=>and_congr_right fun uh=>?_
    have eq :(Fin.cases u b)∘(Fin.cases 0 fun i=>(g i).succ)=Fin.cases u (b∘g) := by
      apply funext
      intro i
      cases i using Fin.cases <;> rfl
    exact (ih _ _ _ _).trans (Iff.of_eq (congrArg (φ.nativeTruth η X (a∘f)) eq))

/-- Incoming extensionality is stated on the *literal* coded carrier. -/
def vpGraphExt : VpSmall 0 2 :=
  .allO (.allO (.imp (.and (.and (.bit 0 1 1) (.bit 0 0 0))
    (.allO (.imp (.bit 0 0 0) (.iff (.bit 1 0 2) (.bit 1 0 1))))) (.eq 1 0)))

theorem vp_graph_ext_native {η X D E B L : M.Domain}
    (diag : ∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)
    (edge : ∀i j,Rd_entry_d i j L↔M.mem i B∧M.mem j B∧Rd_entry_d i j E) :
    vpGraphExt.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)↔Wc_ext_d B L := by
  simp only [vpGraphExt,vpAllO_read,vpImp_read,vpIff_read,VpSmall.nativeTruth]
  constructor
  · intro h i ib j jb eq
    obtain ⟨ih,id⟩ := (diag i).mp ib
    obtain ⟨jh,jd⟩ := (diag j).mp jb
    apply h i ih j jh
    refine ⟨⟨id,jd⟩,fun u uh ud=>?_⟩
    have ub := (diag u).mpr ⟨uh,ud⟩
    have ei : Rd_entry_d u i L↔Rd_entry_d u i E := (edge u i).trans
      ⟨fun h=>h.2.2,fun h=>⟨ub,(diag i).mpr ⟨ih,id⟩,h⟩⟩
    have ej : Rd_entry_d u j L↔Rd_entry_d u j E := (edge u j).trans
      ⟨fun h=>h.2.2,fun h=>⟨ub,(diag j).mpr ⟨jh,jd⟩,h⟩⟩
    exact (ei.symm.trans (eq u ub)).trans ej
  · intro h i ih j jh ⟨⟨id,jd⟩,eq⟩
    have ib := (diag i).mpr ⟨ih,id⟩
    have jb := (diag j).mpr ⟨jh,jd⟩
    refine h i ib j jb (fun u ub=>?_ )
    obtain ⟨uh,ud⟩ := (diag u).mp ub
    exact (edge u i).trans ((and_congr_right fun _=>and_congr (iff_of_true ib jb) (eq u uh ud)).trans (edge u j).symm)
#print axioms vp_small_rename_native
#print axioms vp_graph_ext_native
end UltimateL.RouteCol
