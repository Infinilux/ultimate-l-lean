import ColumnVpGuardTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_output_of_guard {w Q C B L z E T tu td te tv tape y play h s : M.Domain}
    (hw : M.IsOmega w) (yf : M.IsSetFunctionFromTo J y w w) (pf : M.IsSetFunctionFromTo J play w Q)
    (hf : M.IsSetFunctionFromTo J h w w) (sf : M.IsSetFunctionFromTo J s w w)
    (mat : VpTapeMatches (M:=M) tape y play h s)
    (guard : VpLocalGuard Z w C B L z E T tu td te tv tape)
    (digits : ∀ p a,Rd_entry_d p a T → ∃ i,M.mem i w ∧ ∃ n,M.mem n w ∧ KPair_d M a i n)
    (uw : M.mem tu w) (dw : M.mem td w) (ew : M.mem te w) (vw : M.mem tv w) :
    ∃ P,VpPlayRange (M:=M) w play P ∧ VpGameOutput (M:=M) C B L z E T P y := by
  obtain ⟨P,pr⟩ := vp_play_range_exists Z pf
  obtainₛ H,hr := ⟪p ∈ P | ∃ i ∈ w,VpHEntry(play,h,i,p)⟫
  have rangeH i p (iw : M.mem i w) (ip : VpHEntry (M:=M) play h i p) : M.mem p H := by
    obtain ⟨n,in',np⟩ := ip
    exact (hr p).mpr ⟨(pr p).mpr ⟨n,hf.output_mem_of_pairMember in',np⟩,i,iw,n,in',np⟩
  have take p (ph : M.mem p H) := (hr p).mp ph
  have new i (iw : M.mem i w) : ∃ p,M.mem p H ∧ VpTapeH (M:=M) tape i p := by
    obtain ⟨p,pQ,ip⟩ := vp_hentry_total Z pf hf iw
    exact ⟨p,rangeH i p iw ip,(mat.filter i p).mpr ip⟩
  have witness t (tw : M.mem t w) i (iw : M.mem i w) j (jw : M.mem j w) :
      ∃ a k p,NatTriple Z t i j a ∧ VpTapeSelect (M:=M) tape a k ∧ M.mem p H ∧ VpTapeH (M:=M) tape k p := by
    obtain ⟨a,aw,code⟩ := nat_triple_exists Z hw tw iw jw
    obtain ⟨k,kw,ak⟩ := sf.2.2 a aw
    obtain ⟨p,ph,kp⟩ := new k kw
    exact ⟨a,k,p,code,(mat.select a k).mpr ak,ph,kp⟩
  refine ⟨P,pr,H,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨p,ph,op⟩ := new o ow
    exact ⟨p,ph,(guard.1 o p op).1⟩
  · intro p ph
    obtain ⟨pP,i,iw,ip⟩ := take p ph
    have c := guard.1 i p ((mat.filter i p).mpr ip)
    exact ⟨c.1,pP,c.2⟩
  · intro p ph q qP ⟨qc,ne,pq⟩
    obtain ⟨_,i,iw,ip⟩ := take p ph
    obtain ⟨j,jw,jq⟩ := (pr q).mp qP
    obtain ⟨a,k,r,code,ak,rh,kr⟩ := witness tu uw i iw j jw
    have eq := Z.1.eq_of_same_members r q (guard.2.2.1 i iw j jw a k p q r code ak
      ((mat.filter i p).mpr ip) ((mat.playRead j q).mpr jq) kr qc ne pq)
    exact eq ▸ rh
  · intro p ph q qh
    obtain ⟨_,i,iw,ip⟩ := take p ph
    obtain ⟨_,j,jw,jq⟩ := take q qh
    obtain ⟨a,k,r,code,ak,rh,kr⟩ := witness td dw i iw j jw
    exact ⟨r,rh,guard.2.2.2.1 i iw j jw a k p q r code ak ((mat.filter i p).mpr ip)
      ((mat.filter j q).mpr jq) kr⟩
  · intro p pb pP
    obtain ⟨i,iw,ip⟩ := (pr p).mp pP
    obtain ⟨a,k,r,code,ak,rh,kr⟩ := witness te ew i iw i iw
    exact ⟨r,rh,guard.2.2.2.2.1 i iw a k p r code ak ((mat.playRead i p).mpr ip) kr pb⟩
  · intro a
    constructor
    · intro ay
      obtain ⟨i,n,ain⟩ := yf.1.1 a ay
      have in' : Rd_entry_d i n y := ⟨a,ain,ay⟩
      have iw := yf.input_mem_of_pairMember in'
      obtain ⟨b,k,r,code,bk,rh,kr⟩ := witness tv vw i iw i iw
      obtain ⟨a',a'in,ra'⟩ := guard.2.2.2.2.2 i iw b k n r code bk ((mat.real i n).mpr in') kr
      exact ⟨r,rh,kpair_unique_l M Z.1 ain a'in ▸ ra'⟩
    · rintro ⟨p,ph,pa⟩
      obtain ⟨_,i,iw,ip⟩ := take p ph
      obtain ⟨j,jw,n,nw,ajn⟩ := digits p a pa
      obtain ⟨m,mw,jm⟩ := yf.2.2 j jw
      have eq := Z.1.eq_of_same_members m n (guard.2.1 i p j n m a
        ((mat.filter i p).mpr ip) ajn pa ((mat.real j m).mpr jm))
      have jn : Rd_entry_d j n y := eq ▸ jm
      obtain ⟨a',a'jn,a'y⟩ := jn
      exact kpair_unique_l M Z.1 ajn a'jn ▸ a'y
#print axioms vp_output_of_guard
end UltimateL.RouteCol
