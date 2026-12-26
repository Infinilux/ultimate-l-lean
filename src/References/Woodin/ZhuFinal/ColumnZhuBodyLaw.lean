import ColumnZhuActualOrdinalFactor
import ColumnPositiveGenericDecides
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

structure ZhuBodyLaw {M:Structure.{0}} (R P:M.Domain) (G:M.Domain→Prop):Prop where
  sub:∀p,M.mem p P→M.MemberSubset p R
  nonempty:∀p,M.mem p P→∃x,M.mem x p
  decide:∀A,(∃p,G p∧M.MemberSubset p A)∨(∃p,G p∧∀x,M.mem x p→¬M.mem x A)

theorem zhu_body_decides {w R P L A:M.Domain} {G:M.Domain→Prop}
    (_real:Baire_d J w R) (pc:ZhuBodyLaw R P G)
    (_order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (_gen:Generic_d M P L P G):
    (∃p,G p∧M.MemberSubset p A)∨(∃p,G p∧∀x,M.mem x p→¬M.mem x A):=
  pc.decide A

theorem zhu_body_nonempty {w R P p:M.Domain}{G:M.Domain→Prop}
    (_real:Baire_d J w R) (pc:ZhuBodyLaw R P G) (pp:M.mem p P):∃x,M.mem x p:=
  pc.nonempty p pp

include Z in
theorem zhu_positive_partition {R D b C p A B:M.Domain}
    (data:ZhuDegreeData Z R D b C)
    (pos:ZhuPositive (M:=M) b D C p)
    (part:∀x,M.mem x p→M.mem x A∨M.mem x B):
    ZhuPositive (M:=M) b D C A∨ZhuPositive (M:=M) b D C B:=by
  by_cases ap:ZhuPositive (M:=M) b D C A
  · exact .inl ap
  · right
    have bad:∃d,M.mem d D∧∀x,M.mem x A→∀e,M.mem e D→Rd_entry_d x e b→¬Rd_entry_d d e C:=by
      apply Classical.byContradiction
      intro no
      apply ap
      intro d dd
      apply Classical.byContradiction
      intro h
      exact no ⟨d,dd,fun x xa e ed xe de=>h ⟨x,xa,e,ed,xe,de⟩⟩
    obtain ⟨d,dd,no⟩:=bad
    intro e ed
    obtain ⟨f,fd,df,ef⟩:=data.directed d e dd ed
    obtain ⟨x,xp,v,vd,xv,fv⟩:=pos f fd
    exact ⟨x,(part x xp).resolve_left (fun xa=>no x xa v vd xv (data.trans d f v df fv)),
      v,vd,xv,data.trans e f v ef fv⟩

include Z in
theorem zhu_positive_body_decides {R D b C P L A:M.Domain} {G:M.Domain→Prop}
    (data:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G):
    (∃p,G p∧M.MemberSubset p A)∨(∃p,G p∧∀x,M.mem x p→¬M.mem x A):=by
  obtainₛ Q,qr := ⟪p ∈ P | p ⊆ A ∨ ∀x ∈ p,x ∉ A⟫
  obtain ⟨t,tg⟩:=gen.inhabited
  have dense:Dense_d M P L P (fun p=>M.mem p Q) t:=by
    intro p pt
    obtainₛ X,xr := ⟪x ∈ p | x ∈ A⟫
    obtainₛ Y,yr := ⟪x ∈ p | x ∉ A⟫
    have xs:M.MemberSubset X p:=fun x xx=>((xr x).mp xx).1
    have ys:M.MemberSubset Y p:=fun x xy=>((yr x).mp xy).1
    rcases zhu_positive_partition Z data ((pc p).mp pt.1).2 (A:=X) (B:=Y)
      (fun x xp=>by by_cases xa:M.mem x A
                    · exact .inl ((xr x).mpr ⟨xp,xa⟩)
                    · exact .inr ((yr x).mpr ⟨xp,xa⟩)) with xpos|ypos
    · have xP: M.mem X P:=(pc X).mpr ⟨fun x xx=>((pc p).mp pt.1).1 x (xs x xx),xpos⟩
      exact ⟨X,⟨xP,fun e=>KP.mem_irrefl_d K P (e ▸ xP),(order X p).mpr ⟨xP,pt.1,xs⟩⟩,
        (qr X).mpr ⟨xP,.inl (fun x xx=>((xr x).mp xx).2)⟩⟩
    · have yP: M.mem Y P:=(pc Y).mpr ⟨fun x xy=>((pc p).mp pt.1).1 x (ys x xy),ypos⟩
      exact ⟨Y,⟨yP,fun e=>KP.mem_irrefl_d K P (e ▸ yP),(order Y p).mpr ⟨yP,pt.1,ys⟩⟩,
        (qr Y).mpr ⟨yP,.inr (fun x xy=>((yr x).mp xy).2)⟩⟩
  obtain ⟨p,pg,pQ⟩:=gen.meets t tg Q dense
  exact ((qr p).mp pQ).2.elim (fun h=>.inl ⟨p,pg,h⟩) (fun h=>.inr ⟨p,pg,h⟩)

include Z in
theorem zhu_positive_body_law {R D b C P L:M.Domain} {G:M.Domain→Prop}
    (data:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G):ZhuBodyLaw R P G:=by
  refine ⟨fun p pp=>((pc p).mp pp).1,?_,fun A=>zhu_positive_body_decides Z data pc order gen⟩
  intro p pp
  obtain ⟨d,dd⟩:=data.nonempty
  obtain ⟨x,xp,_,_,_,_⟩:=((pc p).mp pp).2 d dd
  exact ⟨x,xp⟩

#print axioms zhu_positive_body_law
end UltimateL.RouteCol
