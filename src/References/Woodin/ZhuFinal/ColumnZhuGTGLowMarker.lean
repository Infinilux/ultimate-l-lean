import ColumnZhuGTGOriginalWindow
import UltimateL_WoodinRemark44CountableBasis
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem zhu_gtg_counted_subset_enclosure {w T:M.Domain}(hw:M.IsOmega w)
    (tr:M.TransitiveSet T)(tc:M.CardinalLessOrEqual I T w)
    {n:Nat}(v:Fin n→M.Domain)(sub:∀i,M.MemberSubset (v i) T):
    ∃P,M.TransitiveSet P∧M.CardinalLessOrEqual I P w∧M.MemberSubset T P∧∀i,M.mem (v i) P:=by
  induction n with
  | zero=>exact ⟨T,tr,tc,fun _ h=>h,fun i=>i.elim0⟩
  | succ n ih=>
    obtain ⟨P,pt,pc,ps,all⟩:=ih (fun i=>v i.succ) (fun i=>sub i.succ)
    obtain ⟨P',pr⟩:=KP.exists_insert K P (v 0)
    have tr':M.TransitiveSet P':=by
      intro a aa b ba
      refine (pr b).mpr (.inl ?_)
      rcases (pr a).mp aa with h|rfl
      · exact pt a h b ba
      · exact ps b (sub 0 b ba)
    exact ⟨P',tr',ZF.countable_insert_l I Z hw pc pr,fun x xt=>(pr x).mpr (.inl (ps x xt)),
      Fin.cases ((pr _).mpr (.inr rfl)) (fun j=>(pr _).mpr (.inl (all j)))⟩

include Z in
/-- The low fields of the actual source deck have one counted
transitive enclosure in the original W stage. The forcing p0 is
a tree on finite natural words, the two pairing tables are actual
finite-natural relations, and x/f/g are actual reals. NO high
certificate alphabet or tree is claimed HC. -/
theorem zhu_gtg_low_marker {a:Fin 18→M.Domain}
    (hw:M.IsOmega (a 0))
    (ht:M.TransitiveSet (a 1))(wh:M.mem (a 0) (a 1))
    (hf:M.IsSetFunctionFromTo I (a 2) (a 0) (a 1))
    (ho:M.IsSetSurjectiveOnto I (a 2) (a 0) (a 1))
    (fh:M.mem (a 3) (a 1))(nh:M.mem (a 4) (a 1))(ih:M.mem (a 5) (a 1))
    (ow:M.mem (a 6) (a 0))
    (npc:Npair_d I (a 0) (a 7))(one:M.mem (a 8) (a 0))
    (ps:M.MemberSubset (a 14) (a 3))
    (xr:Fn0_d (a 0) (a 0) (a 15))(fr:Fn0_d (a 0) (a 0) (a 16))(gr:Fn0_d (a 0) (a 0) (a 17)):
    ∃B,M.TransitiveSet B∧M.CardinalLessOrEqual I B (a 0)∧
      ∀i:Fin 18,i.val<9∨14≤i.val→M.mem (a i) B:=by
  obtain ⟨j,ji,_⟩:=ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal K) hf ho
  obtain ⟨D,dt,dc,ds,dp⟩:=countable_pair_enclosure Z hw ht ⟨j,ji⟩
  obtain ⟨E,et,ec,es,ep⟩:=countable_pair_enclosure Z hw dt dc
  have Hsub:M.MemberSubset (a 1) E:=fun v vh=>es v (ds v vh)
  have Wsub:M.MemberSubset (a 0) E:=fun v vw=>Hsub v (ht _ wh _ vw)
  have real_sub {r:M.Domain}(rf:Fn0_d (a 0) (a 0) r):M.MemberSubset r E:=by
    intro p pp
    obtain ⟨n,nw,m,mw,np⟩:=rf.1 p pp
    exact es p (dp p n m (ht _ wh _ nw) (ht _ wh _ mw) np)
  have hsub:M.MemberSubset (a 2) E:=by
    intro p pp
    obtain ⟨n,m,nm⟩:=hf.1.1 p pp
    have en:Rd_entry_d n m (a 2):=⟨p,nm,pp⟩
    exact es p (dp p n m (ht _ wh _ (hf.input_mem_of_pairMember en)) (hf.output_mem_of_pairMember en) nm)
  have nsub:M.MemberSubset (a 7) E:=by
    obtain ⟨Q,qp,fn⟩:=npc
    intro p pp
    obtain ⟨q,v,qv⟩:=fn.1.1.1.1 p pp
    have qve:Rd_entry_d q v (a 7):=⟨p,qv,pp⟩
    obtain ⟨n,nw,m,mw,nm⟩:=(qp q).mp (fn.1.1.input_mem_of_pairMember qve)
    exact ep p q v (dp q n m (ht _ wh _ nw) (ht _ wh _ mw) nm)
      (ds v (ht _ wh _ (fn.1.1.output_mem_of_pairMember qve))) qv
  let b:Fin 13→M.Domain:=fun i=>[a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 14,a 15,a 16,a 17].get i
  have bs:∀i,M.MemberSubset (b i) E:=
    Fin.cases Wsub (Fin.cases Hsub (Fin.cases hsub
      (Fin.cases (fun x xh=>Hsub x (ht _ fh _ xh))
      (Fin.cases (fun x xh=>Hsub x (ht _ nh _ xh))
      (Fin.cases (fun x xh=>Hsub x (ht _ ih _ xh))
      (Fin.cases (fun x xh=>Wsub x ((hw.isOrdinal K).transitive _ ow _ xh))
      (Fin.cases nsub
      (Fin.cases (fun x xh=>Wsub x ((hw.isOrdinal K).transitive _ one _ xh))
      (Fin.cases (fun x xp=>Hsub x (ht _ fh _ (ps x xp)))
      (Fin.cases (real_sub xr) (Fin.cases (real_sub fr) (Fin.cases (real_sub gr) (fun i=>i.elim0)))))))))))))
  obtain ⟨B,bt,bc,_,all⟩:=zhu_gtg_counted_subset_enclosure Z hw et ec b bs
  refine ⟨B,bt,bc,?_⟩
  intro i il
  rcases il with lt|gt
  · let k:Fin 13:=⟨i.val,by omega⟩
    have eq:b k=a i:=by
      have cases:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8:=by
        omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact eq▸all k
  · have cases:i=14∨i=15∨i=16∨i=17:=by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact all 9
    · exact all 10
    · exact all 11
    · exact all 12

#print axioms zhu_gtg_low_marker
end UltimateL.RouteCol
