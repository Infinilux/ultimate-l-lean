import UltimateL_WoodinGHShortPositive

/-! New positive truth table over a low update-closed space. The exclusion
of all other candidates is inherited from the original instance. -/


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

variable {D m k c u y l : M.Domain}

include real wk reg seed ju in
set_option maxHeartbeats 2300000 in
theorem gh_short_local (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y) (xu : M.mem X U)
    (empty : ∀ i, ¬ M.mem i e) (ex : M.mem e X) (space : GhRelativeAssignments Z Y w X E)
    (h : GhFixedLocal Z Y w X e a s x E)
    (uniq : ∀ y, M.mem y Y → GhFixedLocal Z Y w X e a s y E → y = x) :
    M.mem a U ∧ M.mem s U ∧ M.mem e U ∧ M.mem x U ∧
      GhShortLocal Z U w X e a s x ∧ ∃ n, M.IsSetFunctionFromTo J s n X := by
  have old := h
  obtain ⟨c,L,n,f,g,m,F,k,H,B,_,_,_,_,_,_,_,_,_,_,sm,xx,nw,par,fill,up,prog,ev,kb,gb⟩ := h
  obtain ⟨D,du,cl,fd⟩ := gh_short_slice Z real wk reg seed ju xu ex nw par fill
  have sub := gh_short_into Z ty (uy D du) cl space
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  have oe := Z.1.eq_of_same_members o e (fun j => iff_of_false (zero j) (empty j))
  have gd := (cl f fd).2 e (oe ▸ ow) x xx g up
  obtain ⟨G,tab⟩ := seval_exists_l J Z X L D F prog.2.1.2.1.1
  obtain ⟨V,kv⟩ := (tab.1.2.2 k).mp prog.2.2
  have eq := gh_short_semantics Z cl sub prog.2.1 tab ev prog.2.2 gd
  have gv := (ssat_value_l J Z tab kv g).mp (eq.mpr ⟨H,B,ev,kb,gb⟩)
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨au,su,eu,xxu,cu,lu,nu,fu,gu,mu,Fu,ku,Gu,vu⟩ :=
    gh_cut_local Z real.1 reg.isLimitOrdinal seed.transitive ju wu xu du (fun p pd => (cl p pd).1)
      ex sm xx nw par fd prog tab kv gv
  refine ⟨au,su,eu,xxu,⟨⟨D,du,cl,c,L,n,f,g,m,F,k,G,V,cu,lu,nu,fu,gu,mu,Fu,ku,Gu,vu,
    sm,xx,nw,par,fill,up,prog,tab,kv,gv⟩,?_⟩,n,par⟩
  exact fun y yu pos => uniq y (uy y yu) (gh_short_raise Z ty space old (gh_short_mono Z uy pos))

#print axioms gh_short_local
end UltimateL.Intro.RankMarker
