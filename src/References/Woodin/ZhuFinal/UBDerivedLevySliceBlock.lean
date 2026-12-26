import UBDerivedLevySliceImage
import UBDerivedLevyNativeFullMap
import UBDerivedLevyBlockMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
include CM in
/-- Dense row-initial realization of a slice with the actual fixed
largest coordinate κ. The discarded domain below the birth is not
reintroduced by any name or row completion. -/
theorem zhu_levy_slice_block_map {w lam K D P R B L κ Pfull Rfull : M.Domain}
    (hw : M.IsOmega w) (ol : M.IsOrdinal lam) (sub : M.MemberSubset D lam)
    (κD : M.mem κ D)
    (slice : ZhuLevySlice Z w lam K D P R)
    (high : Levy Z w lam K Pfull Rfull)
    (block : VpLevyBlock Z w D κ B L) :
    ∃ F,Dmap_d B L B P R P F := by
  obtain ⟨C,U,flat⟩ := vp_flat_exists CM hw ol
  have bf q (qB : M.mem q B) : VpFlatCond I w lam q := by
    obtain ⟨f,fin,_,rows⟩:=(block.members q).mp qB
    exact ⟨f,fin,fun ξ s e=>let h:=rows ξ s e;⟨sub _ h.1,h.2⟩⟩
  have pfull p (pP:M.mem p P):M.mem p Pfull:=by
    obtain ⟨fn,lv⟩ := (slice.conditions p).mp pP
    exact (high.conditions p).mpr ⟨fn,fun x y xy=>by obtain ⟨ξ,ξD,n,nw,px,yξ⟩:=lv x y xy;exact ⟨ξ,sub _ ξD,n,nw,px,yξ⟩⟩
  have total q (qB:M.mem q B) : ∃ p,M.mem p P∧VpNativeRead q p := by
    obtain ⟨p,pP,h⟩ := vp_native_read_total CM hw ol high (bf q qB)
    refine ⟨p,(slice.conditions p).mpr ⟨((high.conditions p).mp pP).1,?_⟩,h⟩
    intro x y xy
    obtain ⟨ξ,n,s,kp,ξs,ny⟩ := (vp_native_read_entry CM h).mp xy
    obtain ⟨ξD,m,mw,fn⟩:=((block.members q).mp qB).2.2.2 ξ s ξs
    exact ⟨ξ,ξD,n,hw.transitive (ZF.modelsKP Z) m mw n (fn.input_mem_of_pairMember ny),kp,fn.output_mem_of_pairMember ny⟩
  have mono p q x y (pB:M.mem p B)(qB:M.mem q B)(pq:Entry_d M p q L)
      (xp:VpNativeRead p x)(yq:VpNativeRead q y):M.MemberSubset y x := by
    have pc := (flat.members p).mpr (bf p pB)
    have qc := (flat.members q).mpr (bf q qB)
    exact vp_native_read_mono CM flat ((flat.order p q).mpr ⟨pc,qc,((block.order p q).mp pq).2.2⟩) xp yq
  have make (p : M.Domain) (pP:M.mem p P) (D0:M.Domain) (df:Finite_d I w D0)
      (dsub:M.MemberSubset D0 D)(κ0:M.mem κ D0) :
      ∃ q,M.mem q B ∧ (∀ ξ,M.mem ξ D0→∃ s,Entry_d M ξ s q∧VpNativeRow I w p ξ s) := by
    obtain ⟨q,qC,rows,typed⟩ := vp_native_complete CM hw ol high (pfull p pP) flat df (fun ξ h=>sub _ (dsub _ h))
    obtain ⟨f,fin,qrows⟩ := (flat.members q).mp qC
    obtain ⟨t,kt,_⟩ := rows κ κ0
    exact ⟨q,(block.members q).mpr ⟨f,fin,⟨t,kt⟩,fun ξ s h=>⟨dsub _ (typed ξ s h),(qrows ξ s h).2⟩⟩,rows⟩
  have extendsBlock (r q p a : M.Domain) (rB:M.mem r B) (qB:M.mem q B)
      {D0:M.Domain} (rows:∀ξ,M.mem ξ D0→∃s,Entry_d M ξ s r∧VpNativeRow I w p ξ s)
      (support:∀ξ s,Entry_d M ξ s q→M.mem ξ D0) (qr:VpNativeRead q a) (ap:M.MemberSubset a p):
      Entry_d M r q L := by
    have rr:= (flat.members r).mpr (bf r rB)
    have qq:= (flat.members q).mpr (bf q qB)
    have rq:=vp_native_complete_extends CM flat rr qq rows support qr ap
    exact (block.order r q).mpr ⟨rB,qB,((flat.order r q).mp rq).2.2⟩
  let ρ : Env M 1 := ⟨fun _=>P,fun _=>P⟩
  let φ : BinarySchema 1 := {code:=closedₛ .conj (.mem .newest (.bound 2)) (vp_native_read_m (.bound 1) .newest)}
  have sat q p : φ.denote ρ q p↔M.mem p P∧VpNativeRead q p := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_native_read_sat_l Z.1]; rfl
  obtain ⟨F,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=B) (target:=P)
    (fun q qB=>by obtain ⟨p,pp,h⟩:=total q qB;exact ⟨p,(sat q p).mpr ⟨pp,h⟩⟩)
    (fun q _ p r hp hr=>Z.1.eq_of_same_members p r fun a=>(((sat q p).mp hp).2 a).trans (((sat q r).mp hr).2 a).symm)
    (fun q p _ h=>((sat q p).mp h).1)
  have spec q p := (read q p).trans (and_congr_right fun _=>sat q p)
  refine ⟨F,⟨fun q qB _=>(fn.2.2 q qB).imp fun _ h=>h.2,?_,fn.1.2,?_,?_,?_⟩⟩
  · intro q p qp
    obtain ⟨qB,pP,h⟩ := (spec q p).mp qp
    exact ⟨⟨qB,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ qB)⟩,pP,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ pP)⟩
  · intro p q x y px qy pq
    obtain ⟨pB,xP,h⟩ := (spec p x).mp px
    obtain ⟨qB,yP,k⟩ := (spec q y).mp qy
    exact (slice.order x y).mpr ⟨xP,yP,mono p q x y pB qB pq h k⟩
  · intro p q x y px qy cmp
    obtain ⟨pB,xP,h⟩ := (spec p x).mp px
    obtain ⟨qB,yP,k⟩ := (spec q y).mp qy
    obtain ⟨r,rx,ry⟩ := cmp
    obtain ⟨D1,d1,_,ds1⟩ := vp_flat_support CM hw (bf p pB)
    obtain ⟨D2,d2,_,ds2⟩ := vp_flat_support CM hw (bf q qB)
    obtain ⟨U,ur⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) D1 D2
    have uf := ZF.finite_union_l I Z hw d1 d2 ur
    obtain ⟨V,vr⟩ := KP.intersection_exists_d (ZF.modelsKP Z) U D
    have vf := ZF.finite_subset_l I Z uf (fun a ha=>((vr a).mp ha).1)
    obtain ⟨D0,dr⟩ := KP.exists_insert (ZF.modelsKP Z) V κ
    have df := ZF.finite_insert_l I Z hw vf dr
    have dd : M.MemberSubset D0 D := fun a ha=>((dr a).mp ha).elim (fun h=>((vr a).mp h).2) (fun eq=>eq.symm ▸ κD)
    obtain ⟨t,tB,rows⟩ := make r rx.1 D0 df dd ((dr κ).mpr (.inr rfl))
    have tp := extendsBlock t p r x tB pB rows (fun ξ s ξs=>(dr ξ).mpr (.inl ((vr ξ).mpr
      ⟨(ur ξ).mpr (.inl (ds1 ξ s ξs)),((block.members p).mp pB).2.2.2 ξ s ξs |>.1⟩))) h ((slice.order r x).mp rx.2.2).2.2
    have tq := extendsBlock t q r y tB qB rows (fun ξ s ξs=>(dr ξ).mpr (.inl ((vr ξ).mpr
      ⟨(ur ξ).mpr (.inr (ds2 ξ s ξs)),((block.members q).mp qB).2.2.2 ξ s ξs |>.1⟩))) k ((slice.order r y).mp ry).2.2
    exact ⟨t,⟨tB,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ tB),tp⟩,tq⟩
  · intro p pP _
    obtain ⟨D1,d1,_,ds1⟩ := vp_native_support CM hw high (pfull p pP)
    obtain ⟨V,vr⟩ := KP.intersection_exists_d (ZF.modelsKP Z) D1 D
    have vf := ZF.finite_subset_l I Z d1 (fun a ha=>((vr a).mp ha).1)
    obtain ⟨D0,dr⟩ := KP.exists_insert (ZF.modelsKP Z) V κ
    have df := ZF.finite_insert_l I Z hw vf dr
    have dd : M.MemberSubset D0 D := fun a ha=>((dr a).mp ha).elim (fun h=>((vr a).mp h).2) (fun eq=>eq.symm ▸ κD)
    obtain ⟨q,qB,rows⟩ := make p pP D0 df dd ((dr κ).mpr (.inr rfl))
    obtain ⟨x,xP,qx⟩ := fn.2.2 q qB
    have h := ((spec q x).mp qx).2.2
    refine ⟨q,x,qx,(slice.order x p).mpr ⟨xP,pP,?_⟩⟩
    intro a ap
    obtain ⟨u,y,pa⟩ := ((slice.conditions p).mp pP).1.1.1.1 a ap
    obtain ⟨ξ,ξD,n,nw,pu,yξ⟩ := ((slice.conditions p).mp pP).2 u y ⟨a,pa,ap⟩
    have ny : VpNativeAt p ξ n y := ⟨u,pu,a,pa,ap⟩
    obtain ⟨s,ξs,row⟩ := rows ξ ((dr ξ).mpr (.inl ((vr ξ).mpr ⟨ds1 ξ n y ny,ξD⟩)))
    exact (h a).mpr ⟨ξ,n,s,u,y,pa,pu,ξs,row.2 n y ny⟩

#print axioms zhu_levy_slice_block_map
end UltimateL.RouteCol
