import ColumnZhuBodyLaw
import UBPositiveGenericReal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem zhu_positive_countable_cover {w R D b C U p F:M.Domain}
    (B:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (pos:ZhuPositive (M:=M) b D C p)
    (cover:∀x,M.mem x p→∃i,M.mem i w∧Rd_entry_d x i F):
    ∃i,M.mem i w∧∃q,M.MemberSubset q p∧ZhuPositive (M:=M) b D C q∧
      ∀x,M.mem x q→Rd_entry_d x i F:=by
  obtainₛ A,ar := ⟪d ∈ D | ∃x ∈ p,rd_entry0_sat_l(x,d,b)⟫
  obtainₛ N,nr := ⟪d ∈ D | d ∉ A⟫
  obtainₛ Kc,pow := ⟪𝒫(D)⟫
  have au:M.mem A U:=by
    rcases maximal_decides_d K pow ul (fun d da=>((ar d).mp da).1) nr with yes|no
    · exact yes
    · obtain ⟨_,d,dd,dc⟩:=(cone N).mp no
      obtain ⟨x,xp,e,ed,xe,de⟩:=pos d dd
      exact (((nr e).mp (dc e ed de)).2 ((ar e).mpr ⟨ed,x,xp,xe⟩)).elim
  obtainₛ V,uv := ⟪D ∪ w⟫
  obtainₛ Q,_rel,qr := ⟪d,i ∈ V | ∃x ∈ p,rd_entry0_sat_l(x,d,b)∧rd_entry0_sat_l(x,i,F)⟫ using J
  have qs d (da:M.mem d A):∃i,M.mem i w∧Rd_entry_d d i Q:=by
    obtain ⟨dd,x,xp,xd⟩:=(ar d).mp da
    obtain ⟨i,iw,xi⟩:=cover x xp
    exact ⟨i,iw,(qr d i).mpr ⟨(uv d).mpr (.inl dd),(uv i).mpr (.inr iw),x,xp,xd,xi⟩⟩
  obtain ⟨i,iw,Y,yu,hit⟩:=gh_stable_digit Z ul cc au qs
  obtainₛ q,qr' := ⟪x ∈ p | rd_entry0_sat_l(x,i,F)⟫
  refine ⟨i,iw,q,fun x xq=>((qr' x).mp xq).1,?_,fun x xq=>((qr' x).mp xq).2⟩
  intro d dd
  obtain ⟨_,e,ed,ec⟩:=(cone Y).mp yu
  obtain ⟨v,vd,dv,ev⟩:=B.directed d e dd ed
  obtain ⟨_,_,x,xp,xv,xi⟩:=(qr v i).mp (hit v (ec v vd ev))
  exact ⟨x,(qr' x).mpr ⟨xp,xi⟩,v,vd,xv,dv⟩

include Z in
theorem zhu_generic_countable_section {w R D b C U P L f p:M.Domain}{G:M.Domain→Prop}
    (B:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G) (pg:G p)
    (cover:∀x,M.mem x p→∃n,M.mem n w∧Rd_entry_d x n f):
    ∃n,M.mem n w∧∃q,G q∧∀x,M.mem x q→Rd_entry_d x n f:=by
  obtainₛ Q,qr := ⟪q ∈ P | ∃n ∈ w,∀x ∈ q,rd_entry0_sat_l(x,n,f)⟫
  have dense:Dense_d M P L P (fun q=>M.mem q Q) p:=by
    intro q qp
    obtain ⟨n,nw,C0,Cq,Cp,hit⟩:=zhu_positive_countable_cover Z B ul cc cone
      ((pc q).mp qp.1).2 (F:=f) (fun x xq=>cover x (((order q p).mp qp.2.2).2.2 x xq))
    have CP: M.mem C0 P:=(pc C0).mpr ⟨fun x xc=>((pc q).mp qp.1).1 x (Cq x xc),Cp⟩
    exact ⟨C0,⟨CP,fun e=>KP.mem_irrefl_d K P (e ▸ CP),(order C0 q).mpr ⟨CP,qp.1,Cq⟩⟩,
      (qr C0).mpr ⟨CP,n,nw,hit⟩⟩
  obtain ⟨q,qg,qQ⟩:=gen.meets p pg Q dense
  obtain ⟨_,n,nw,hit⟩:=(qr q).mp qQ
  exact ⟨n,nw,q,qg,hit⟩

#print axioms zhu_positive_countable_cover
#print axioms zhu_generic_countable_section
end UltimateL.RouteCol
