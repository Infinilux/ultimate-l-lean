import ColumnLCFDStrongNormalityPrior
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCTailLex / lcTailLex_m (p q) in M using Z,I,Z.1 :=
  ⟪∃i α j β,kpair0_sat_l(p,i,α)∧kpair0_sat_l(q,j,β)∧(i∈j∨(i=j∧α∈β))⟫

include C in
theorem tail_lex_read {p q i α j β:M.Domain} (pij:KPair_d M p i α) (qjb:KPair_d M q j β):
    LCTailLex (M:=M) p q↔M.mem i j∨(i=j∧M.mem α β):=by
  refine ⟨?_,fun h=>⟨i,α,j,β,pij,qjb,h.imp id (fun ⟨eq,ab⟩=>⟨eq ▸ fun _=>Iff.rfl,ab⟩)⟩⟩
  rintro ⟨i',α',j',β',p',q',h⟩
  obtain ⟨rfl,rfl⟩:=I.injective pij p'
  obtain ⟨rfl,rfl⟩:=I.injective qjb q'
  exact h.imp id (fun ⟨eq,ab⟩=>⟨Z.1.eq_of_same_members _ _ eq,ab⟩)

include C in
theorem tail_lex_trichotomy {κ X P p q:M.Domain}
    (oκ:M.IsOrdinal κ) (prod:M.IsCartesianProduct I P κ κ) (sub:M.MemberSubset X P)
    (px:M.mem p X) (qx:M.mem q X):p=q∨LCTailLex (M:=M) p q∨LCTailLex (M:=M) q p:=by
  obtain ⟨i,ik,α,ak,pij⟩:=(prod p).mp (sub p px)
  obtain ⟨j,jk,β,bk,qjb⟩:=(prod q).mp (sub q qx)
  rcases oκ.wellOrder.linear.compare i ik j jk with eq|ij|ji
  · obtain rfl:=Z.1.eq_of_same_members _ _ eq
    rcases oκ.wellOrder.linear.compare α ak β bk with eq|ab|ba
    · obtain rfl:=Z.1.eq_of_same_members _ _ eq
      exact .inl (kpair_unique_l M Z.1 pij qjb)
    · exact .inr (.inl ((tail_lex_read C pij qjb).mpr (.inr ⟨rfl,ab⟩)))
    · exact .inr (.inr ((tail_lex_read C qjb pij).mpr (.inr ⟨rfl,ba⟩)))
  · exact .inr (.inl ((tail_lex_read C pij qjb).mpr (.inl ij)))
  · exact .inr (.inr ((tail_lex_read C qjb pij).mpr (.inl ji)))

theorem tail_lex_rank {κ X P:M.Domain} (oκ:M.IsOrdinal κ)
    (prod:M.IsCartesianProduct I P κ κ) (sub:M.MemberSubset X P):
    ∃τ F,M.IsOrdinal τ∧M.IsSetInjectionFromTo I F X τ∧M.IsSetSurjectiveOnto I F X τ∧
      ∀p q i j,Rd_entry_d p i F→Rd_entry_d q j F→(LCTailLex (M:=M) p q↔M.mem i j):=by
  obtainₛ L,lf,lr:=⟪p,q∈X | LCTailLex(p,q)⟫ using I
  have wf:Wf_rel_d X L:=by
    intro Y ys ne
    obtain ⟨p,py⟩:=ne
    obtain ⟨i,ik,α,ak,pair⟩:=(prod p).mp (sub p (ys p py))
    obtainₛ A,ar:=⟪j∈κ | ∃q∈Y,∃β,kpair0_sat_l(q,j,β)⟫
    obtain ⟨j,ja,mj⟩:=KP.mem_minimal_exists_d K ⟨i,(ar i).mpr ⟨ik,p,py,α,pair⟩⟩
    obtain ⟨jk,q,qy,β,qjb⟩:=(ar j).mp ja
    obtain ⟨j',jk',β',bk',qpair⟩:=(prod q).mp (sub q (ys q qy))
    obtain ⟨rfl,rfl⟩:=I.injective qjb qpair
    obtainₛ B,br:=⟪β∈κ | ∃q∈Y,kpair0_sat_l(q,j,β)⟫
    obtain ⟨β,bb,mb⟩:=KP.mem_minimal_exists_d K ⟨β,(br β).mpr ⟨bk',q,qy,qjb⟩⟩
    obtain ⟨bk,r,ry,rjb⟩:=(br β).mp bb
    refine ⟨r,ry,fun s sy sr=>?_⟩
    obtain ⟨l,lk,γ,gk,slg⟩:=(prod s).mp (sub s (ys s sy))
    rcases (tail_lex_read C slg rjb).mp ((lr s r).mp sr).2.2 with lj|⟨rfl,gb⟩
    · exact mj l ((ar l).mpr ⟨lk,s,sy,γ,slg⟩) lj
    · exact mb γ ((br γ).mpr ⟨gk,s,sy,slg⟩) gb
  obtain ⟨τ,F,ot,ff,onto,rank⟩:=wr_exists_l I Z wf
  have dec p q i j (pi:Rd_entry_d p i F) (qj:Rd_entry_d q j F) (pq:LCTailLex (M:=M) p q):M.mem i j:=
    ((rank.2.2 q j qj).2 i).mpr ⟨p,i,ff.input_mem_of_pairMember pi,(lr p q).mpr ⟨ff.input_mem_of_pairMember pi,ff.input_mem_of_pairMember qj,pq⟩,pi,.inl rfl⟩
  have inj p q i (pi:Rd_entry_d p i F) (qi:Rd_entry_d q i F):p=q:=by
    rcases tail_lex_trichotomy C oκ prod sub (ff.input_mem_of_pairMember pi) (ff.input_mem_of_pairMember qi) with eq|pq|qp
    · exact eq
    · exact (KP.mem_irrefl_d K i (dec p q i i pi qi pq)).elim
    · exact (KP.mem_irrefl_d K i (dec q p i i qi pi qp)).elim
  refine ⟨τ,F,ot,⟨ff,inj⟩,onto,fun p q i j pi qj=>⟨dec p q i j pi qj,?_⟩⟩
  intro ij
  rcases tail_lex_trichotomy C oκ prod sub (ff.input_mem_of_pairMember pi) (ff.input_mem_of_pairMember qj) with rfl|pq|qp
  · exact (KP.mem_irrefl_d K i ((ff.1.2 p i j pi qj).symm ▸ ij)).elim
  · exact pq
  · exact (KP.mem_irrefl_d K j ((ot.mem (ff.output_mem_of_pairMember qj)).transitive i ij j (dec q p j i qj pi qp))).elim

#print axioms tail_lex_rank
end UltimateL.RouteCol.LCFD
