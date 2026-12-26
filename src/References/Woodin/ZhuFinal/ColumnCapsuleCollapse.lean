import ColumnCapsuleDiagram
import YesMetaZFC.SetTheory.Card.OrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A fixed capsule's numeric truth uses the same two named objects. -/
theorem vp_capsule_map_truth {w x B D R F a b : M.Domain}
    (h : Wc_map_d D R B F)
    (cg : ∀ a b,M.mem a D→M.mem b D→
      (∀t,M.mem t D→(Rd_entry_d t a R↔Rd_entry_d t b R))→
      ∀p,M.mem p D→Rd_entry_d a p R→Rd_entry_d b p R)
    (aw : Rd_entry_d a w F) (bx : Rd_entry_d b x F) :
    Rr_denote_d I D R vp_capsule_m (fun i=>[a,b].get i)↔
      VpCapsuleFrameAt w B∧GhNativeRootDecoder (M:=M) B x decode := by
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
  have truth := vp_relation_cover_l Z nb f onto edge vp_capsule_m vp_capsule_closed v ⟨w,wb⟩
  rw [same,vals] at truth
  exact truth.trans (vp_capsule_truth Z h.transitive wb xb)

theorem vp_capsule_iso_truth {w x B D R F a b : M.Domain}
    (h : Wc_iso_d D R B F) (aw : Rd_entry_d a w F) (bx : Rd_entry_d b x F) :
    Rr_denote_d I D R vp_capsule_m (fun i=>[a,b].get i)↔
      VpCapsuleFrameAt w B∧GhNativeRootDecoder (M:=M) B x decode := by
  have edge i j u v (iu : Rd_entry_d i u F) (jv : Rd_entry_d j v F) := h.member i
    (h.function.bound_l iu).1 j (h.function.bound_l jv).1 u (h.function.bound_l iu).2 v (h.function.bound_l jv).2 iu jv
  have map : Wc_map_d D R B F := ⟨h.transitive,h.function,h.onto,fun a ad x xb ax y yb=>⟨fun yx=>by
    obtain ⟨b,bd,by'⟩ := h.onto y yb
    exact ⟨b,bd,(edge b a y x by' ax).mpr yx,by'⟩,fun ⟨b,_,ba,by'⟩=>(edge b a y x by' ax).mp ba⟩⟩
  exact vp_capsule_map_truth Z map (gh_forward_congr Z map edge) aw bx

theorem vp_capsule_raw_congr {D R a b : M.Domain}
    (h : Rr_denote_d I D R vp_capsule_m (fun i=>[a,b].get i)) :
      ∀i j,M.mem i D→M.mem j D→
        (∀t,M.mem t D→(Rd_entry_d t i R↔Rd_entry_d t j R))→
        ∀p,M.mem p D→Rd_entry_d i p R→Rd_entry_d j p R := by
  have raw : Rr_denote_d I D R gh_raw_congr_m (fun _=>a) := by
    exact h.2.2
  exact (vp_raw_congr_relation Z).mp raw

/-- Collapse a reflected, ranked actual diagram. Every old marked
object is fixed by its exact predecessor relation, and the fixed
capsule carries the same x and original decoder, not a new root. -/
theorem vp_capsule_ranked_collapse {w κ D R ρ T G D₀ R₀ a b x : M.Domain}
    (hw : M.IsOmega w) (dw : M.MemberSubset D w) (oκ : M.IsOrdinal κ)
    (rf : Fn0_d w κ ρ)
    (rank : ∀i j u v,M.mem i w→M.mem j w→Rd_entry_d i j R→
      Rd_entry_d i u ρ→Rd_entry_d j v ρ→M.mem u v)
    (gt : M.IsSetInjectionFromTo I G T w) (tt : M.TransitiveSet T)
    (d₀ : ∀i,M.mem i D₀↔∃t,Rd_entry_d t i G)
    (edge₀ : ∀i j,Rd_entry_d i j R₀↔∃u v,Rd_entry_d u i G∧Rd_entry_d v j G∧M.mem u v)
    (sub : M.MemberSubset D₀ D)
    (edges : ∀i j,M.mem i w→M.mem j D₀→(Rd_entry_d i j R↔Rd_entry_d i j R₀))
    (wa : Rd_entry_d w a G) (xb : Rd_entry_d x b G)
    (truth : Rr_denote_d I D R vp_capsule_m (fun i=>[a,b].get i)) :
    ∃B,M.TransitiveSet B∧HCActual (M:=M) w B∧M.MemberSubset T B∧M.mem w B∧M.mem x B∧
      VpCapsuleFrameAt w B∧GhNativeRootDecoder (M:=M) B x decode := by
  obtain ⟨B,F,h⟩ := wc_map_exists_l Z (vp_numeric_relation_wf Z dw rf oκ rank)
  have chart s i (si : Rd_entry_d s i G) : M.mem i D := sub i ((d₀ i).mpr ⟨s,si⟩)
  have pred s i (si : Rd_entry_d s i G) j (jd : M.mem j D) :
      Rd_entry_d j i R↔∃t,M.mem t s∧Rd_entry_d t j G := by
    refine ((edges j i (dw j jd) ((d₀ i).mpr ⟨s,si⟩)).trans (edge₀ j i)).trans ⟨?_,?_⟩
    · rintro ⟨u,v,uj,vi,uv⟩
      exact ⟨u,(gt.2 v s i vi si) ▸ uv,uj⟩
    · rintro ⟨t,ts,tj⟩
      exact ⟨t,s,tj,si,ts⟩
  have full s i t (si : Rd_entry_d s i G) (ts : M.mem t s) : ∃j,Rd_entry_d t j G :=
    (gt.1.2.1 t).mp (tt s (gt.1.input_mem_of_pairMember si) t ts)
  have fixed s i (si : Rd_entry_d s i G) : Rd_entry_d i s F := by
    obtain ⟨y,_,iy⟩ := h.function.2.1 i (chart s i si)
    exact (collapsed_anchor Z (T:=T) h chart pred full si iy) ▸ iy
  have tb : M.MemberSubset T B := by
    intro s st
    obtain ⟨i,si⟩ := (gt.1.2.1 s).mp st
    exact (h.function.bound_l (fixed s i si)).2
  have aw := fixed w a wa
  have bx := fixed x b xb
  obtain ⟨frame,root⟩ := (vp_capsule_map_truth Z h (vp_capsule_raw_congr Z truth) aw bx).mp truth
  have count := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) (ZF.exists_inclusionInjection Z I dw)
    (fn0_function_l K h.function) h.onto
  obtain ⟨C,c⟩ := KP.exists_insert K B B
  have ct : M.TransitiveSet C := by
    intro z zc a az
    exact (c a).mpr (.inl (((c z).mp zc).elim (fun zb=>h.transitive z zb a az) (fun eq=>eq ▸ az)))
  obtain ⟨q,qf⟩ := ZF.countable_insert_l I Z hw count c
  exact ⟨B,h.transitive,⟨C,q,ct,(c B).mpr (.inr rfl),fn0_of_function_l K qf.1,
    fun a _ b _ i _ ai bi=>qf.2 a b i ai bi⟩,tb,(h.function.bound_l aw).2,(h.function.bound_l bx).2,frame,root⟩

#print axioms vp_capsule_map_truth
#print axioms vp_capsule_iso_truth
#print axioms vp_capsule_raw_congr
#print axioms vp_capsule_ranked_collapse
end UltimateL.RouteCol

