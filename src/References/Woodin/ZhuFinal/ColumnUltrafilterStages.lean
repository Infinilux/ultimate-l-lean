import ColumnMathiasCountable
import YesMetaZFC.SetTheory.Filter.Extension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate OldFilter / oldFilter_m (Y F₀ G a F) in M :=
  ⟪∀ t,t ∈ F ↔ t ∈ Y ∧ (t ∈ F₀ ∨ AttrOld(G,a,t))⟫

set_predicate Complement / complement_m (X B C) in M :=
  ⟪∀ x,x ∈ C ↔ x ∈ X ∧ x ∉ B⟫

set_predicate AdjFilter / adjFilter_m (X F B H) in M :=
  ⟪∀ t,t ∈ H ↔ t ⊆ X ∧ ∃ s ∈ F,∀ x ∈ s,x ∈ B → x ∈ t⟫

set_predicate FilterStage / filterStage_m (X Y F₀ E G a H) in M using Z.1 :=
  ⟪∃ F B C,OldFilter(Y,F₀,G,a,F) ∧ rd_entry0_sat_l(a,B,E) ∧ Complement(X,B,C) ∧
    ((¬ (filter_sat_d(X,F) ∧ Proper_d(F)) ∧ GhEqual(H,F₀)) ∨
      ((filter_sat_d(X,F) ∧ Proper_d(F)) ∧
        ((C ∈ F ∧ GhEqual(H,F)) ∨ (C ∉ F ∧ AdjFilter(X,F,B,H)))))⟫

include Z in
theorem filter_stage_recursion {X Y F₀ E α : M.Domain} (pow : M.IsPowerSetOf Y X)
    (Fsub : M.MemberSubset F₀ Y)
    (enum : M.IsSetFunctionFromTo J E α Y) (oα : M.IsOrdinal α) :
    ∃ P G,M.IsPowerSetOf P Y ∧ M.IsSetFunctionFromTo J G α P ∧
      ∀ a H,Rd_entry_d a H G → FilterStage (M:=M) X Y F₀ E G a H := by
  obtain ⟨P,pp⟩ := ZF.exists_powerSet Z Y
  obtain ⟨R,wf,edge⟩ := wf_membership_l Z α
  let φ : BinarySchema 5 := ⟨closedₛ filterStage_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[E,F₀,Y,X].get i,fun _=>X⟩
  have sat G a H : φ.denote (ρ.push G) a H ↔ FilterStage (M:=M) X Y F₀ E G a H := by
    exact filterStage_sat_l Z Z (((ρ.push G).push a).push H) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have total a G (aα : M.mem a α) (funG : M.IsSetFunction J G)
      (ready : ∀ b,M.mem b α → Rd_entry_d b a R → ∃ d,M.mem d P ∧ Rd_entry_d b d G) :
      ∃ H,M.mem H P ∧ φ.denote (ρ.push G) a H := by
    obtainₛ F,fr := ⟪t ∈ Y | t ∈ F₀ ∨ AttrOld(G,a,t)⟫
    obtain ⟨B,BY,aB⟩ := enum.2.2 a aα
    obtainₛ C,cr := ⟪x ∈ X | x ∉ B⟫
    by_cases filt : IsFilter_d X F ∧ Proper_d F
    · by_cases cF : M.mem C F
      · exact ⟨F,(pp F).mpr (fun t tf=>((fr t).mp tf).1),(sat G a F).mpr
          ⟨F,B,C,fr,aB,cr,.inr ⟨filt,.inl ⟨cF,rfl⟩⟩⟩⟩
      · obtain ⟨H,hH,_,_,hr⟩ := adjoin_exists_d K pow filt.1 ((pow B).mp BY)
        exact ⟨H,(pp H).mpr (fun t th=>(pow t).mpr (hH.1 t th)),(sat G a H).mpr
          ⟨F,B,C,fr,aB,cr,.inr ⟨filt,.inr ⟨cF,hr⟩⟩⟩⟩
    · exact ⟨F₀,(pp F₀).mpr Fsub,(sat G a F₀).mpr ⟨F,B,C,fr,aB,cr,.inl ⟨filt,rfl⟩⟩⟩
  have unique a G D H H' (aα : M.mem a α) (fg : M.IsSetFunction J G) (fd : M.IsSetFunction J D)
      (agree : ∀ b v,M.mem b α → Rd_entry_d b a R → (Rd_entry_d b v G ↔ Rd_entry_d b v D))
      (hg : φ.denote (ρ.push G) a H) (hd : φ.denote (ρ.push D) a H') : H=H' := by
    have old x : AttrOld (M:=M) G a x ↔ AttrOld (M:=M) D a x := by
      refine exists_congr fun b=>and_congr_right fun ba=>exists_congr fun v=>and_congr ?_ Iff.rfl
      have h := oα.transitive a aα b ba
      exact agree b v h ((edge b a).mpr ⟨h,aα,ba⟩)
    obtain ⟨F,B,C,fr,aB,cr,h⟩ := (sat G a H).mp hg
    obtain ⟨F',B',C',fr',aB',cr',h'⟩ := (sat D a H').mp hd
    obtain rfl : B=B' := enum.1.2 a B B' aB aB'
    obtain rfl : C=C' := Z.1.eq_of_same_members C C' fun x=>(cr x).trans (cr' x).symm
    obtain rfl : F=F' := Z.1.eq_of_same_members F F' fun x=>(fr x).trans ((and_congr Iff.rfl (or_congr Iff.rfl (old x))).trans (fr' x).symm)
    rcases h with h|⟨f,h⟩
    · exact h.2.trans ((h'.resolve_right (fun k=>h.1 k.1)).2).symm
    · obtain ⟨_,k⟩ := h'.resolve_left (fun k=>k.1 f)
      rcases h with ⟨c,eq⟩|⟨nc,hr⟩
      · exact eq.trans ((k.resolve_right (fun nk=>nk.1 c)).2).symm
      · exact Z.1.eq_of_same_members H H' fun x=>(hr x).trans ((k.resolve_left (fun k=>nc k.1)).2 x).symm
  obtain ⟨G,fn,law⟩ := wf_bounded_recursion_l J total unique Z wf
  exact ⟨P,G,pp,fn,fun a H aH=>(sat G a H).mp (law a H aH)⟩

#print axioms filter_stage_recursion
end UltimateL.RouteCol
