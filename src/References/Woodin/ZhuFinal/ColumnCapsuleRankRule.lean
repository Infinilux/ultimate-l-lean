import ColumnCapsuleAnchorPass
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpNumericRankBad / vpNumericRankBad_m (i j p c qi qj qc a b w κ A k rt one) in M using Z.1 :=
  ⟪i∈w∧j∈w∧kpair0_sat_l(p,i,j)∧Nr_tag_coord_d(A,k,rt,p,c)∧
    a∈κ∧b∈κ∧(∃u∈w,kpair0_sat_l(qi,u,a))∧(∃v∈w,kpair0_sat_l(qj,v,b))∧
    (∃d∈κ,kpair0_sat_l(qc,one,d))∧¬ a∈b⟫

noncomputable abbrev vpNumericRankRule (U w κ A k rt one : M.Domain) : Af_rule M where
  arity := 9
  parameters := 6
  carrier := U
  args := fun i=>[w,κ,A,k,rt,one].get i
  guard := vpNumericRankBad_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14)
  closed := by apply vpNumericRankBad_m_freeClosed <;> rfl
  bounded := by
    dsimp [vpNumericRankBad_m]
    exact .conj (.mem ..) (.conj (.mem ..) (.conj (kpair0_delta_l ..) (.conj (nr_tag_coord_delta_l ..)
      (.conj (.mem ..) (.conj (.mem ..) (.conj (.existsMem _ (kpair0_delta_l ..))
        (.conj (.existsMem _ (kpair0_delta_l ..)) (.conj (.existsMem _ (kpair0_delta_l ..)) (.neg (.mem ..))))))))))
  queries := [(0,4),(1,5),(3,6)]

include Z in
theorem vp_numeric_rank_reject {U w κ A k rt one g : M.Domain} :
    (vpNumericRankRule U w κ A k rt one).reject_d g↔
      ∃i j p c qi qj qc a b,M.mem i U∧M.mem j U∧M.mem p U∧M.mem c U∧
      M.mem qi U∧M.mem qj U∧M.mem qc U∧M.mem a U∧M.mem b U∧
      VpNumericRankBad (M:=M) i j p c qi qj qc a b w κ A k rt one∧
      Rd_entry_d i qi g∧Rd_entry_d j qj g∧Rd_entry_d c qc g := by
  constructor
  · rintro ⟨v,hv,guard,read⟩
    exact ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,hv 0,hv 1,hv 2,hv 3,hv 4,hv 5,hv 6,hv 7,hv 8,
      (vpNumericRankBad_sat_l Z _ ..).mp guard,read (0,4) (.head _),read (1,5) (.tail _ (.head _)),
      read (3,6) (.tail _ (.tail _ (.head _)))⟩
  · rintro ⟨i,j,p,c,qi,qj,qc,a,b,iu,ju,pu,cu,qiu,qju,qcu,au,bu,bad,ir,jr,cr⟩
    let v : Fin 9→M.Domain := fun k=>[i,j,p,c,qi,qj,qc,a,b].get k
    refine ⟨v,Fin.cases iu (Fin.cases ju (Fin.cases pu (Fin.cases cu (Fin.cases qiu
      (Fin.cases qju (Fin.cases qcu (Fin.cases au (Fin.cases bu (fun j=>j.elim0))))))))),?_,?_⟩
    · exact (vpNumericRankBad_sat_l Z _ ..).mpr bad
    · intro r rr
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at rr
      rcases rr with rfl|rfl|rfl
      · exact ir
      · exact jr
      · exact cr

include Z in
theorem vp_numeric_rank_pass {w κ A E k f ρ Q g U R : M.Domain}
    {n} {φ : Nr_formula n} (p : Kq_num_program_d w A E k φ)
    (ff : Fn0_d w w f) (rf : Fn0_d w κ ρ)
    (prod : M.IsCartesianProduct J Q w κ)
    (au : M.MemberSubset A U) (qu : M.MemberSubset Q U) (ku : M.MemberSubset κ U)
    (zip : Td_zip_d f ρ g)
    (edges : Nr_bits_read_d A k f p.one (p.X 1) p.rt R) :
    ¬(vpNumericRankRule U w κ A k p.rt p.one).reject_d g ↔
      ∀i j a b,M.mem i w→M.mem j w→Rd_entry_d i j R→
        Rd_entry_d i a ρ→Rd_entry_d j b ρ→M.mem a b := by
  have rtw := p.tag_mem p.rt (.tail _ (.head _))
  have project {i q u a} (iq : Rd_entry_d i q g) (pair : KPair_d M q u a) :
      Rd_entry_d i u f∧Rd_entry_d i a ρ := by
    obtain ⟨x,y,ix,iy,c⟩ := (zip i q).mp iq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair c
    exact ⟨ix,iy⟩
  constructor
  · intro no i j a b iw jw ij ia jb
    obtain ⟨r,rp⟩ := J.total i j
    have rX := (p.grid.square_l r).mpr ⟨i,iw,j,jw,rp⟩
    obtain ⟨c,key,co⟩ := (edges r rX).mpr (by
      obtain ⟨q,qp,qr⟩ := ij
      exact kpair_unique_l M Z.1 qp rp ▸ qr)
    obtain ⟨u,uw,iu⟩ := ff.2.1 i iw
    obtain ⟨v,vw,jv⟩ := ff.2.1 j jw
    obtain ⟨d,dk,cd⟩ := rf.2.1 c (ff.bound_l co).1
    obtain ⟨qi,pi⟩ := J.total u a
    obtain ⟨qj,pj⟩ := J.total v b
    obtain ⟨qc,pc⟩ := J.total p.one d
    apply Classical.byContradiction
    intro ne
    exact no ((vp_numeric_rank_reject Z).mpr ⟨i,j,r,c,qi,qj,qc,a,b,
      au i (p.naturals i iw),au j (p.naturals j jw),au r (p.rows 1 r rX),
      au c (p.naturals c (ff.bound_l co).1),
      qu qi ((prod qi).mpr ⟨u,uw,a,(rf.bound_l ia).2,pi⟩),
      qu qj ((prod qj).mpr ⟨v,vw,b,(rf.bound_l jb).2,pj⟩),
      qu qc ((prod qc).mpr ⟨p.one,p.ow,d,dk,pc⟩),ku a (rf.bound_l ia).2,ku b (rf.bound_l jb).2,
      ⟨iw,jw,rp,key,(rf.bound_l ia).2,(rf.bound_l jb).2,⟨u,uw,pi⟩,⟨v,vw,pj⟩,⟨d,dk,pc⟩,ne⟩,
      (zip i qi).mpr ⟨u,a,iu,ia,pi⟩,(zip j qj).mpr ⟨v,b,jv,jb,pj⟩,(zip c qc).mpr ⟨p.one,d,co,cd,pc⟩⟩)
  · intro strict bad
    obtain ⟨i,j,r,c,qi,qj,qc,a,b,_,_,_,_,_,_,_,_,_,fail,iq,jq,cq⟩ := (vp_numeric_rank_reject Z).mp bad
    obtain ⟨iw,jw,rp,key,ak,bk,⟨u,uw,pi⟩,⟨v,vw,pj⟩,⟨d,dk,pc⟩,ne⟩ := fail
    have ia := (project iq pi).2
    have jb := (project jq pj).2
    have co := (project cq pc).1
    have ij := (nr_edge_eq_l Z.1 p.iso ff p.grid edges iw jw rp ⟨c,key,co⟩).mp rfl
    exact ne (strict i j a b iw jw ij ia jb)

#print axioms vp_numeric_rank_reject
#print axioms vp_numeric_rank_pass
end UltimateL.RouteCol

