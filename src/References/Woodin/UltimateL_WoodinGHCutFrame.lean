import UltimateL_WoodinGHCutTapeSyntax
import UltimateL_WoodinGHCutLocal
import UltimateL_WoodinGHCutRank

/-! Expose the rank and assignment set already used by an actual positive
reading. The equivalence introduces no new constraint on that reading. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

def GhCutFrame (Y w q x α X E : M.Domain) : Prop :=
  ∃ z p t e a s, M.mem w Y ∧ M.mem x Y ∧ M.mem X Y ∧ M.mem e Y ∧ M.mem a Y ∧ M.mem s Y ∧
    GhPairCert J Y α z t ∧ GhPairCert J Y t p q ∧ Vr_d Y α X ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem e X ∧ GhSyntaxTape Z Y w a z ∧ GhSeqTape Z Y w s p ∧
    GhRelativeAssignments Z Y w X E ∧ GhFixedLocal Z Y w X e a s x E ∧
    ∀ y, M.mem y Y → GhFixedLocal Z Y w X e a s y E → y = x

theorem gh_cut_frames (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (hw : M.IsOmega w) (wy : M.mem w Y) :
    GhFixedHit (M:=M) Y q x ↔ ∃ α X E, GhCutFrame Z Y w q x α X E := by
  rw [gh_root_tape_read Z ty ry hw wy]
  constructor
  · rintro ⟨α,z,p,t,X,e,a,s,w',xy,xY,ey,ay,sy,h,k,rank,zero,ex,sc,os,E,se,g⟩
    exact ⟨α,X,E,z,p,t,e,a,s,w',xy,xY,ey,ay,sy,h,k,rank,zero,ex,sc,os,se,g⟩
  rintro ⟨α,X,E,z,p,t,e,a,s,w',xy,xY,ey,ay,sy,h,k,rank,zero,ex,sc,os,se,g⟩
  exact ⟨α,z,p,t,X,e,a,s,w',xy,xY,ey,ay,sy,h,k,rank,zero,ex,sc,os,E,se,g⟩

include real wk reg seed ju in
set_option maxHeartbeats 2100000 in
theorem gh_cut_local_down (ty : M.TransitiveSet Y) (xu : M.mem X U) (eu : M.mem E U)
    (ex : M.mem e X) (assign : GhRelativeAssignments Z Y w X E)
    (h : GhFixedLocal Z Y w X e a s x E) :
    M.mem a U ∧ M.mem s U ∧ M.mem e U ∧ M.mem x U ∧
      GhFixedLocal Z U w X e a s x E ∧ ∃ n, M.IsSetFunctionFromTo J s n X := by
  obtain ⟨c,L,n,f,g,m,F,k,H,D,_,_,_,fy,_,_,_,_,_,_,st,xx,nw,par,fill,up,prog,ev,kd,gd⟩ := h
  have fe := (assign.2 f fy).mpr (fill.function_l J par ex)
  have space (v) (ve : M.mem v E) := (assign.2 v (ty E assign.1 v ve)).mp ve
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨au,su,eu',xu',cu,lu,nu,fu,gu,mu,Fu,ku,hu,du⟩ :=
    gh_cut_local Z real.1 reg.isLimitOrdinal seed.transitive ju wu xu eu space ex st xx nw par fe prog ev kd gd
  exact ⟨au,su,eu',xu',
    ⟨c,L,n,f,g,m,F,k,H,D,cu,lu,nu,fu,gu,mu,Fu,ku,hu,du,st,xx,nw,par,fill,up,prog,ev,kd,gd⟩,
    n,par⟩

#print axioms gh_cut_frames
#print axioms gh_cut_local_down
end UltimateL.Intro.RankMarker
