import UltimateL_WoodinGHProjectionMaps

/-! A total operation computing the negative projection on supported
inputs. Its finite rows use the full join regardless of the witness.
Applying the flip first supplies support. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {D L E s f X : M.Domain} (hw : M.IsOmega ω)
  (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
  (ord : M.IsOrdinal B) (bk : M.mem B κ)

variable {H J₀ G : M.Domain} (space : Fseq_space_d J ω Q H)
  (prod : M.IsCartesianProduct J D ω B) (words : Fseq_space_d J ω D G)
  (full : GhJoinTree Z ω P Q H J₀ B e D G U)

set_predicate GhProjectOutput / ghProjectOutput_m (ω P Q e N B D U κ I F p W) in M using Z, Z.1 :=
  ⟪GhPresentation(ω,p,I,W) ∧
    ∀ s μ, rd_entry0_sat_l(s,μ,W) → GhProjectRow(ω,P,Q,e,N,B,D,U,κ,F,p,s,μ)⟫

set_predicate GhNoWitness / ghNoWitness_m (ω P J₀ F p W) in M :=
  ⟪∀ x, Fn0_d(ω,ω,x) → (GhAccept(ω,p,W,x) ↔
    ¬ ∃ y, Fn0_d(ω,ω,y) ∧ GhClosedPair(ω,J₀,x,y) ∧ GhAccept(ω,P,F,y))⟫

include pair space in
theorem gh_support_choice (rows : GhRowLaw (M := M) ω P F) :
    ∃ T, Tree_d H T ∧ GhFiniteSupport (M := M) ω P Q T F ∧
      (GhSupported Z ω P F → StrongPrefixHomogeneity Z ω P Q H T F ∧
        ∀ x, Fn0_d ω ω x → (Tp_projection_d J ω ω Q H T x ↔ GhAccept (M := M) ω P F x)) := by
  by_cases h : GhSupported Z ω P F
  · obtain ⟨T,t,s,k⟩ := gh_supported_at Z space h pair
    exact ⟨T,t,s,fun _ => k⟩
  refine ⟨H,⟨fun _ k => k,fun _ _ _ k _ => k⟩,?_,fun k => (h k).elim⟩
  intro n s μ nw sf su
  obtain ⟨Y,yw,u,_⟩ := rows s n μ nw sf su
  refine ⟨Y,u.1.2.1,?_⟩
  intro v vy
  have vf := (yw v).mp vy
  obtain ⟨q,qf,z⟩ := td_zip_exists_l Z pair sf vf
  exact ⟨vf,q,(space q).mpr ⟨n,nw,fn0_function_l K qf⟩,qf,z⟩

include wk pair inj schedule index tab alpha hw reg weak ord bk space prod words full in
set_option maxHeartbeats 2000000 in
theorem gh_projection_table (dc : Dc_d J ω) (rows : GhRowLaw (M := M) ω P F) :
    ∃ W, GhProjectOutput Z ω P Q e N B D U κ I F p W ∧
      (GhSupported Z ω P F → GhNoWitness (M := M) ω P J₀ F p W) := by
  obtain ⟨T,tree,supp,ready⟩ := gh_support_choice Z pair space rows
  obtain ⟨V,ut,join⟩ := gh_plain_join Z (ω := ω) (P := P) (Q := Q) (T := T)
    (J₀ := J₀) (B := B) (e := e) (D := D) (G := G)
  obtain ⟨_,L,lf,src⟩ := gh_plain_sources Z index hw (P := B) (Q := D) (T := V) (κ := κ)
  obtain ⟨_,E₀,ef,maps⟩ := gh_plain_batch_maps Z wk pair inj schedule index tab alpha hw
    (D := D) (U := V)
  have assign := gh_batch_assignments Z wk pair inj schedule index tab alpha hw reg weak ord bk
    src maps lf ef
  obtain ⟨Y,W,wf,_,read⟩ := gh_club_table Z hw wk reg assign
  refine ⟨W,⟨⟨⟨Y,wf⟩,?_,fun x xf M₀ r =>
    gh_batch_coherent Z wk pair inj schedule index tab alpha hw reg src maps assign xf read r⟩,?_⟩,?_⟩
  · intro s n μ _ sf su
    obtain ⟨X,xs,u,c⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s μ).mp su).2
    exact ⟨X,xs,u,gh_row_cc wk u c⟩
  · intro s μ su
    obtain ⟨si,row⟩ := (read s μ).mp su
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have sn := fn0_of_function_l K sf
    obtain ⟨_,_,_,_,_,stage,enc,yw,ff,im,maxμ⟩ :=
      gh_batch_row Z wk pair inj schedule index tab alpha hw reg src maps assign sn row
    exact gh_project_row Z hw inj schedule tab tree supp full join wk reg weak ord bk pair index
      alpha nw sn stage enc yw ff im maxμ
  intro sup x xf
  obtain ⟨hom,test⟩ := ready sup
  obtain ⟨M₀,_,r⟩ := gh_normalized_prefix_tower Z hw index wf xf
  refine (gh_accept_iff r).trans ⟨?_,?_⟩
  · rintro joint ⟨y,yf,guard,ye⟩
    obtain ⟨z,zf,ap⟩ := gh_approx_thread Z hw reg maps assign dc read r wf xf joint
    exact gh_batch_obstruction Z inj schedule index tab hw reg.isCardinal.1 space tree prod words
      join yf guard zf ap dc rows hom ((test y yf).mpr ye)
  · intro neg
    refine gh_batch_joint Z wk pair inj schedule index tab alpha hw reg weak ord bk src maps
      assign xf read r prod words ut ?_
    intro hit
    obtain ⟨y,yf,guard,yp⟩ := gh_join_projects Z hw pair space inj prod words join xf hit
    exact neg ⟨y,yf,guard,(test y yf).mp yp⟩

#print axioms gh_support_choice
#print axioms gh_projection_table
end UltimateL.Intro.RankMarker
