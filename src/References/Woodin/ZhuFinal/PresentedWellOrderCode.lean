import ColumnPresentedSmallFormula
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1600000

theorem vpAllO_read {η X:M.Domain} {n m}(φ:VpSmall (n+1) m) (a:Fin n→M.Domain) (b:Fin m→M.Domain) :
    (VpSmall.allO φ).nativeTruth η X a b↔∀ i,M.mem i η→φ.nativeTruth η X (Fin.cases i a) b := by
  change (¬∃i,M.mem i η∧¬φ.nativeTruth η X (Fin.cases i a) b)↔_
  exact ⟨fun h i ih=>Classical.byContradiction fun no=>h ⟨i,ih,no⟩,fun h ⟨i,ih,no⟩=>no (h i ih)⟩

theorem vpAllR_read {η X:M.Domain} {n m}(φ:VpSmall n (m+1)) (a:Fin n→M.Domain) (b:Fin m→M.Domain) :
    (VpSmall.allR φ).nativeTruth η X a b↔∀ i,M.mem i X→φ.nativeTruth η X a (Fin.cases i b) := by
  change (¬∃i,M.mem i X∧¬φ.nativeTruth η X a (Fin.cases i b))↔_
  exact ⟨fun h i ih=>Classical.byContradiction fun no=>h ⟨i,ih,no⟩,fun h ⟨i,ih,no⟩=>no (h i ih)⟩

theorem vpOr_read {η X:M.Domain} {n m}(φ ψ:VpSmall n m) (a:Fin n→M.Domain) (b:Fin m→M.Domain) :
  (VpSmall.or φ ψ).nativeTruth η X a b↔φ.nativeTruth η X a b∨ψ.nativeTruth η X a b := by
  change (¬(¬φ.nativeTruth η X a b∧¬ψ.nativeTruth η X a b))↔_
  classical
  exact ⟨fun h=>by by_cases l:φ.nativeTruth η X a b; exact .inl l; exact .inr (Classical.byContradiction fun no=>h ⟨l,no⟩),
    fun h no=>h.elim no.1 no.2⟩

theorem vpImp_read {η X:M.Domain} {n m}(φ ψ:VpSmall n m) (a:Fin n→M.Domain) (b:Fin m→M.Domain) :
  (VpSmall.imp φ ψ).nativeTruth η X a b↔(φ.nativeTruth η X a b→ψ.nativeTruth η X a b) :=
  (vpOr_read (.neg φ) ψ a b).trans ⟨fun h p=>h.elim (fun no=>(no p).elim) id,
    fun h=>Classical.byCases (fun p=>Or.inr (h p)) Or.inl⟩

theorem vpIff_read {η X:M.Domain} {n m}(φ ψ:VpSmall n m) (a:Fin n→M.Domain) (b:Fin m→M.Domain) :
  (VpSmall.iff φ ψ).nativeTruth η X a b↔(φ.nativeTruth η X a b↔ψ.nativeTruth η X a b) :=
  (and_congr (vpImp_read φ ψ a b) (vpImp_read ψ φ a b)).trans ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

/-- Field is the diagonal of relation code D. Edges are independent
of D (so this also works for arbitrary directed graphs). -/
def diagField {n m:Nat} (D:Fin m) (x:Fin n):VpSmall n m := .bit D x x

/-- Fixed two-relation formula: D supplies the carrier and E supplies
the directed graph. Every nonempty actual subset of D has a minimal
node. Codes of subsets are accessed only via their diagonals. -/
def graphWF : VpSmall 0 2 :=
  .allR (VpSmall.imp
    (.exO (.and (diagField 1 0) (diagField 0 0)))
    (.exO (.and (.and (diagField 1 0) (diagField 0 0))
      (.allO (VpSmall.imp (.and (diagField 1 0) (diagField 0 0))
        (.neg (.bit 2 0 1)))))))

set_predicate GraphMinRaw / graphMinRaw_m (η X D E) in M :=
  ⟪∀ A∈X,(∃ x∈η,rd_entry0_sat_l(x,x,D)∧rd_entry0_sat_l(x,x,A))→
    ∃ x∈η,rd_entry0_sat_l(x,x,D)∧rd_entry0_sat_l(x,x,A)∧
      ∀ y∈η,rd_entry0_sat_l(y,y,D)∧rd_entry0_sat_l(y,y,A)→¬rd_entry0_sat_l(y,x,E)⟫

theorem graphWF_native {η X D E:M.Domain}:
    graphWF.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)↔GraphMinRaw η X D E := by
  simp only [graphWF,vpAllR_read,vpImp_read,vpAllO_read,VpSmall.nativeTruth,diagField]
  constructor
  · intro h A ax ex; obtain ⟨x,xh,⟨xd,xa⟩,least⟩:=h A ax ex; exact ⟨x,xh,xd,xa,least⟩
  · intro h A ax ex; obtain ⟨x,xh,xd,xa,least⟩:=h A ax ex; exact ⟨x,xh,⟨xd,xa⟩,least⟩

theorem graphWF_exact {η X P D E B L:M.Domain} (prod:M.IsCartesianProduct J P η η)
    (pow:M.IsPowerSetOf X P)
    (field:∀ x,M.mem x B↔M.mem x η∧Rd_entry_d x x D)
    (rel:∀ x y,Rd_entry_d x y L↔M.mem x B∧M.mem y B∧Rd_entry_d x y E) :
    GraphMinRaw η X D E↔∀ A,M.MemberSubset A B→(∃ x,M.mem x A)→
      ∃ x,M.mem x A∧∀ y,M.mem y A→¬Rd_entry_d y x L := by
  constructor
  · intro h A sub ne
    obtainₛ C,cr,read:=⟪x,y∈η | x∈A∧x=y⟫ using J
    have cx:= (pow C).mpr (fun p pc=>by
      obtain ⟨x,y,xy⟩:=cr.1 p pc
      have hit:Rd_entry_d x y C:=⟨p,xy,pc⟩
      obtain ⟨xh,yh,_,_⟩:=(read x y).mp hit
      exact (prod p).mpr ⟨x,xh,y,yh,xy⟩)
    obtain ⟨x,xa⟩:=ne
    obtain ⟨xh,xd⟩:=(field x).mp (sub x xa)
    obtain ⟨y,yh,yd,yc,least⟩:=h C cx ⟨x,xh,xd,(read x x).mpr ⟨xh,xh,xa,rfl⟩⟩
    refine ⟨y,((read y y).mp yc).2.2.1,fun z za zy=>?_⟩
    obtain ⟨zh,zd⟩:=(field z).mp (sub z za)
    exact least z zh ⟨zd,(read z z).mpr ⟨zh,zh,za,rfl⟩⟩ ((rel z y).mp zy).2.2
  · intro h C cx ne
    obtainₛ A,ar:=⟪x∈B | rd_entry0_sat_l(x,x,C)⟫ using J
    obtain ⟨x,xh,xd,xc⟩:=ne
    obtain ⟨y,ya,least⟩:=h A (fun y ya=>((ar y).mp ya).1)
      ⟨x,(ar x).mpr ⟨(field x).mpr ⟨xh,xd⟩,xc⟩⟩
    obtain ⟨yb,yc⟩:=(ar y).mp ya
    obtain ⟨yh,yd⟩:=(field y).mp yb
    exact ⟨y,yh,yd,yc,fun z zh ⟨zd,zc⟩ ze=>by
      have zb:=(field z).mpr ⟨zh,zd⟩
      exact least z ((ar z).mpr ⟨zb,zc⟩) ((rel z y).mpr ⟨zb,yb,ze⟩)⟩

#print axioms graphWF_native
#print axioms graphWF_exact
end UltimateL.RouteUniform
