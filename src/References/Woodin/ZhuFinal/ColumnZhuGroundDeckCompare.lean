import ColumnZhuActualClassDeck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
set_option maxHeartbeats 3500000

include ZE in
/-- Compare the actual old-class deck with the inverse ground deck
through a genuine common ambient full all-ordinal model. The two
ordinal seed images must literally agree; this is not inferred from
similar real domains or independently chosen seed codes. -/
theorem zhu_ground_deck_compare (m:FullMap M E)(i:FullMap N E)
    (allM:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧m.map a₀=a)
    (allN:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧i.map a₀=a)
    {A w Λ P Q C F T NP one cr cd:M.Domain}{A₀:N.Domain}
    (ae:i.map A₀=m.map A)
    (dec:ZhuDeckDecode Z A w Λ P Q C F T NP one cr cd):
    ∃s:Fin 11→N.Domain,
      (∀j,i.map (s j)=m.map (([w,Λ,P,Q,C,F,T,NP,one,cr,cd]:List M.Domain).get j))∧
      ZhuDeckDecode W A₀ (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10):=by
  have moved:=zhu_deck_decode_image Z ZE m allM dec
  obtain ⟨s,eq,yes⟩:=zhu_deck_decode_down W ZE i (A₀:=A₀) allN (ae.symm▸moved)
  have read:(fun j:Fin 11=>[m.map w,m.map Λ,m.map P,m.map Q,m.map C,m.map F,m.map T,m.map NP,
      m.map one,m.map cr,m.map cd].get j)=(fun j=>m.map (([w,Λ,P,Q,C,F,T,NP,one,cr,cd]:List M.Domain).get j)):=by
    funext j
    exact Fin.cases (motive:=fun i:Fin 11=>[m.map w,m.map Λ,m.map P,m.map Q,m.map C,m.map F,m.map T,m.map NP,
      m.map one,m.map cr,m.map cd].get i=m.map (([w,Λ,P,Q,C,F,T,NP,one,cr,cd]:List M.Domain).get i)) rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))))) j
  exact ⟨s,fun j=>(eq j).trans (congrFun read j),yes⟩

#print axioms zhu_ground_deck_compare
end UltimateL.RouteCol
