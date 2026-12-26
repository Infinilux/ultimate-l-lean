import ColumnVpRankCollection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Full Separation in the actual rank union: reflect to a true lower
set structure, relativize every quantifier to that set, then use the
already proved rudimentary Δ0 separation in its genuine enclosure. -/
theorem vp_rank_full_separation {B P θ F D κ w : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ) (wθ : M.mem w θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (stages : ∀a Y,Rd_entry_d a Y F→M.CardinalLessOrEqual I Y κ)
    (tr : M.TransitiveSet D) (cl : Rd_closed_d D)
    (enc : ∀x,M.mem x D→∃U,M.mem U D∧M.TransitiveSet U∧M.mem x U)
    (ne : Nonempty {x // M.mem x D}) :
    Sep_schema_d (rt_model_l D ne) := by
  let N := rt_model_l D ne
  intro n φ ρ A
  obtain ⟨U,ud,ut,au⟩ := enc A.val A.property
  obtain ⟨E,ed,et,ue,cover⟩ := rd_finite_enclosed_l K cl ud ut
    (List.ofFn (fun i=>(ρ.bound i).val)) (by
      intro x xx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp xx
      exact enc _ (ρ.bound i).property)
  obtain ⟨a,Y,ay,ey⟩ := (read E).mp ed
  have aθ := (rec.1.2.2 a).mpr ⟨Y,ay⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec ay
  obtain ⟨c,R,sm,rr⟩ := smdl_membership_l I Z (ne.elim fun x=>⟨x.val,x.property⟩)
  obtain ⟨γ,X,d,S,gθ,go,ag,xt,sub,elem,cut⟩ := vp_growing_elementary_cut C rec read reg κθ wθ limit hw inf stages sm aθ
  have xd := vp_growing_cut_member Z rec read gθ cut
  have ax : M.mem A.val X := (cut A.val).mpr ⟨a,Y,ag,ay,yt E ey A.val (ue _ au)⟩
  have px i : M.mem (ρ.bound i).val X :=
    (cut _).mpr ⟨a,Y,ag,ay,yt E ey _ (cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  let neX : Nonempty {x // M.mem x X} := ⟨⟨A.val,ax⟩⟩
  let V := rt_model_l X neX
  let η : Env V n := ⟨fun i=>⟨(ρ.bound i).val,px i⟩,fun _=>⟨A.val,ax⟩⟩
  have agree (x : N.Domain) (xa : N.mem x A) :
      φ.denote ρ x↔φ.denote η ⟨x.val,xt A.val ax x.val xa⟩ := by
    let σ : Env (smdl_structure_l I (R:=R) sub.source.2.1) (n+1) := ⟨(ρ.push x).bound,(ρ.push x).free⟩
    let τ : Env (smdl_structure_l I (R:=S) sub.target.2.1) (n+1) :=
      ⟨(η.push ⟨x.val,xt A.val ax x.val xa⟩).bound,(η.push ⟨x.val,xt A.val ax x.val xa⟩).free⟩
    have elemread := selem_source_l I Z hw sub elem φ.code.erase φ.code.closed σ τ (Fin.cases rfl (fun _=>rfl))
    have sm' := smem_sub_l I (show Smem_d I c D R from ⟨sm,rr⟩) sub
    exact (UnarySchema.denote_iff φ ρ x).trans
      ((smem_formula_l I ⟨sm,rr⟩ ne _ (ρ.push x)).trans
        (elemread.trans ((smem_formula_l I sm' neX _ (η.push ⟨x.val,xt A.val ax x.val xa⟩)).symm.trans
          (UnarySchema.denote_iff φ η ⟨x.val,xt A.val ax x.val xa⟩).symm)))
  obtain ⟨W,wd,wt,xw⟩ := enc X xd
  let ζ : Env M (n+1) := (image_env_l Subtype.val ρ).push X
  let terms : Fin (n+1)→Term (n+2) := Fin.cases .newest (fun i=>.bound ⟨i.val+2,by omega⟩)
  let ψ : Delta0UnarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ φ.code.closed _ _ rfl (Fin.cases rfl (fun _=>rfl))]
      lr_rel_m φ.code.erase (.bound 1) terms
    delta0 := deltaₛ lr_rel_delta_l .. }
  have readψ (x : N.Domain) (xa : N.mem x A) :
      ψ.toUnarySchema.denote ζ x.val↔φ.denote ρ x := by
    rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
    simp only [ψ,Definitional.ClosedFormula.erase_of_open]
    exact (vp_rt_rel_read C xt neX φ.code.erase φ.code.closed
      (η.push ⟨x.val,xt A.val ax x.val xa⟩) (ζ.push x.val) (.bound 1) terms rfl
      (Fin.cases rfl (fun _=>rfl))).trans ((UnarySchema.denote_iff φ η _).symm.trans
        ((agree x xa).symm.trans (UnarySchema.denote_iff φ ρ x)))
  obtain ⟨Q,qd,qr⟩ := rd_separation_l K cl tr wd wt ψ ζ
    (Fin.cases xw (fun i=>wt X xw _ (px i))) (wt X xw A.val ax)
  exact ⟨⟨Q,qd⟩,fun x=>(qr x.val).trans (and_congr_right fun h=>readψ x h)⟩

#print axioms vp_rank_full_separation
end UltimateL.RouteCol

