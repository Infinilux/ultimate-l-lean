import UltimateL_WoodinSTDegreeFormula

/-! A definable atlas for each genuine normalized input.
Use *all* positive good degrees. Existence of a conull good subset
suffices for measure one; no choice of a witnessing cone is recorded. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w S R D U G Y ξ ν T H L F r A₀ Words C V P Q B N : M.Domain}

variable (j : Fin 6) in
set_predicate GhSTColumn / ghSTColumn_m (G C V) in M using Z.1 :=
  ⟪GhSTPairOnly(V) ∧ ∀ d x, rd_entry0_sat_l(d,x,V) ↔ d ∈ G ∧ GhLarsonAtlasAt[j] (C,d,x)⟫

include Z in
private theorem column_of_field {X : M.Domain} {j : Fin 6}
    (field : GhLarsonAtlasField G C X V j) : GhSTColumn (M:=M) j G C V :=
  ⟨(fn0_function_l K field.1).1.1,field.2⟩

include Z in
private theorem column_unique {V' : M.Domain} {j : Fin 6}
    (h : GhSTColumn (M:=M) j G C V) (g : GhSTColumn (M:=M) j G C V') : V=V' :=
  gh_st_entry_ext Z h.1 g.1 (fun d x => (h.2 d x).trans (g.2 d x).symm)

set_option maxHeartbeats 2200000 in
set_predicate GhSTPickedAtlas / ghSTPickedAtlas_m (w S R Y T H L F r D U G V P Q B N) in M using Z, Z.1, K :=
  ⟪GhSDegrees(S,R,D) ∧ GhSCone(R,D,U) ∧ GhSTGood(w,S,R,D,Y,G) ∧
    ∃ C, GhSTCoordGraph(w,S,R,T,H,L,F,r,G,C) ∧
      GhSTColumn[0] (G,C,V) ∧ GhSTColumn[1] (G,C,P) ∧ GhSTColumn[2] (G,C,Q) ∧
      GhSTColumn[3] (G,C,B) ∧ GhSTColumn[4] (G,C,N)⟫

include Z in
theorem gh_st_local_unique {D' U' G' V' P' Q' B' N' : M.Domain}
    (h : GhSTPickedAtlas (M:=M) w S R Y T H L F r D U G V P Q B N)
    (g : GhSTPickedAtlas (M:=M) w S R Y T H L F r D' U' G' V' P' Q' B' N') :
    D=D' ∧ U=U' ∧ G=G' ∧ V=V' ∧ P=P' ∧ Q=Q' ∧ B=B' ∧ N=N' := by
  obtain ⟨hd,hu,hg,c,hc,hv,hp,hq,hb,hn⟩ := h
  obtain ⟨gd,gu,gg,c',gc,gv,gp,gq,gb,gn⟩ := g
  have d : D=D' := Z.1.eq_of_same_members _ _ fun x => (hd x).trans (gd x).symm
  subst D'
  have u : U=U' := Z.1.eq_of_same_members _ _ fun x => (hu x).trans (gu x).symm
  have m : G=G' := Z.1.eq_of_same_members _ _ fun x => (hg x).trans (gg x).symm
  subst G'
  have cl : c=c' := gh_st_entry_ext Z hc.1 gc.1 (fun d t => (hc.2 d t).trans (gc.2 d t).symm)
  subst c'
  exact ⟨rfl,u,rfl,column_unique Z hv gv,column_unique Z hp gp,column_unique Z hq gq,
    column_unique Z hb gb,column_unique Z hn gn⟩

set_option maxHeartbeats 2800000 in
theorem gh_st_local_exists
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (source : GhLarsonBooleanSource Z w R Y ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x Y) :
    ∃ G VS PS QS BS TS ES WS V PL QL BL TL EL VW,
      GhSTPickedAtlas (M:=M) w S R Y T H L F r D U G V PL QL BL TL ∧ M.mem G U ∧
      GhLarsonActualDegreeAtlas Z w S R G Y VS PS QS BS TS ES WS V PL QL BL TL EL VW := by
  obtain ⟨G₀,gu,good₀⟩ := gh_larson_actual_positive_arithmetic_cone Z real ad dc degrees mu ultra oξ sξ ne
  obtain ⟨A,ac⟩ := gh_larson_good_arithmetic_set Z w S R D
  obtainₛ G,cut := ⟪d ∈ A | ∃ x ∈ d, x ∈ Y⟫
  have pure : GhSTGood (M:=M) w S R D Y G := by
    intro d
    exact (cut d).trans ((and_congr (ac d) Iff.rfl).trans and_assoc)
  have large := ultra.1.2.2.1 G₀ G gu (fun d dg => (pure d).mpr (good₀ d dg))
    (fun d dg => ((pure d).mp dg).1)
  have good d (dg : M.mem d G) : M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d :=
    (ac d).mp ((cut d).mp dg).1
  obtain ⟨_,Code,VS,PS,QS,BS,TS,ES,V,PL,QL,BL,TL,EL,cf,code,vf,pf,qf,bf,tf,ef,pack⟩ :=
    gh_larson_collect_atlas_on_good_arithmetic Z real degrees good base oξ sξ
      source.ordinal source.nodes fields.2
  obtain ⟨WS,VW,wf,wide⟩ := gh_larson_collect_good_omega_two Z real.1 degrees good
  refine ⟨G,VS,PS,QS,BS,TS,ES,WS,V,PL,QL,BL,TL,EL,VW,
    ⟨degrees,mu,pure,Code,⟨(fn0_function_l K cf).1.1,code⟩,column_of_field Z vf,
     column_of_field Z pf,column_of_field Z qf,column_of_field Z bf,column_of_field Z tf⟩,large,
    vf.1,pf.1,qf.1,bf.1,tf.1,ef.1,wf,wide,?_⟩
  intro d A P Q B τ ep δ da dp dq db dt de dw
  obtain ⟨t,dc,p⟩ := pack _ _ _ _ _ _ _ da dp dq db dt de
  obtain ⟨dg,v⟩ := (wide d δ).mp dw
  obtain ⟨x,xr,dx⟩ := (degrees d).mp (good d dg).1
  exact gh_larson_read_numbered_degree Z real source base fields xr dx ((code d t).mp dc).2 v p

#print axioms gh_st_local_exists
#print axioms gh_st_local_unique
end UltimateL.Intro.RankMarker
