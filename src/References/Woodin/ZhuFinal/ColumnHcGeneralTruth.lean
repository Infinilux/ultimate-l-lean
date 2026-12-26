import ColumnCapsuleDownLocal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2400000

theorem vp_general_map_truth {w x B D R F a b:M.Domain}
    (h:Wc_map_d D R B F)
    (cg:∀ a b,M.mem a D→M.mem b D→(∀t,M.mem t D→(Rd_entry_d t a R↔Rd_entry_d t b R))→
      ∀p,M.mem p D→Rd_entry_d a p R→Rd_entry_d b p R)
    (aw:Rd_entry_d a w F) (bx:Rd_entry_d b x F) {φ:Formula 1 2} (cl:φ.FreeClosed) :
    Rr_denote_d I D R φ (fun i=>[a,b].get i) ↔
      Formula.satisfies (⟨fun i=>[⟨w,(h.function.bound_l aw).2⟩,⟨x,(h.function.bound_l bx).2⟩].get i,
        fun _=>⟨w,(h.function.bound_l aw).2⟩⟩ : Env (rt_model_l B ⟨⟨w,(h.function.bound_l aw).2⟩⟩) 2) φ := by
  have ad := (h.function.bound_l aw).1
  have bd := (h.function.bound_l bx).1
  have wb := (h.function.bound_l aw).2
  have xb := (h.function.bound_l bx).2
  let nb : Nonempty {z//M.mem z B} := ⟨⟨w,wb⟩⟩
  let hd : ∃z,M.mem z D := ⟨a,ad⟩
  obtain ⟨f,e,onto,_⟩ := collapse_formula Z hd h cg nb
  have edge (i j : {z//M.mem z D}) :
      Rd_entry_d i.val j.val R↔M.mem (f i).val (f j).val :=
    h.member_l Z cg (e i) (e j)
  let v : Fin 2→{z//M.mem z D} := fun i=>[⟨a,ad⟩,⟨b,bd⟩].get i
  have same : (fun i=>(v i).val)=(fun i=>[a,b].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have fw : f ⟨a,ad⟩ = ⟨w,wb⟩ := Subtype.ext
    ((fn0_function_l K h.function).1.2 a _ _ (e ⟨a,ad⟩) aw)
  have fx : f ⟨b,bd⟩ = ⟨x,xb⟩ := Subtype.ext
    ((fn0_function_l K h.function).1.2 b _ _ (e ⟨b,bd⟩) bx)
  have vals : (fun i=>f (v i))=(fun i=>[⟨w,wb⟩,⟨x,xb⟩].get i) :=
    funext (Fin.cases fw (Fin.cases fx (fun i=>i.elim0)))
  have truth := vp_relation_cover_l Z nb f onto edge φ cl v ⟨w,wb⟩
  rw [same,vals] at truth
  exact truth

theorem vp_general_iso_truth {w x B D R F a b:M.Domain}
    (h:Wc_iso_d D R B F) (aw:Rd_entry_d a w F) (bx:Rd_entry_d b x F) {φ:Formula 1 2} (cl:φ.FreeClosed):
    Rr_denote_d I D R φ (fun i=>[a,b].get i) ↔
      Formula.satisfies (⟨fun i=>[⟨w,(h.function.bound_l aw).2⟩,⟨x,(h.function.bound_l bx).2⟩].get i,
        fun _=>⟨w,(h.function.bound_l aw).2⟩⟩ : Env (rt_model_l B ⟨⟨w,(h.function.bound_l aw).2⟩⟩) 2) φ := by
  have edge i j u v (iu : Rd_entry_d i u F) (jv : Rd_entry_d j v F) := h.member i
    (h.function.bound_l iu).1 j (h.function.bound_l jv).1 u (h.function.bound_l iu).2 v (h.function.bound_l jv).2 iu jv
  have map : Wc_map_d D R B F := ⟨h.transitive,h.function,h.onto,fun a ad x xb ax y yb=>⟨fun yx=>by
    obtain ⟨b,bd,by'⟩ := h.onto y yb
    exact ⟨b,bd,(edge b a y x by' ax).mpr yx,by'⟩,fun ⟨b,_,ba,by'⟩=>(edge b a y x by' ax).mp ba⟩⟩
  exact vp_general_map_truth Z map (gh_forward_congr Z map edge) aw bx cl

#print axioms vp_general_map_truth
#print axioms vp_general_iso_truth
end UltimateL.RouteCol

