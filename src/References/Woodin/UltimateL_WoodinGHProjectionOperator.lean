import UltimateL_WoodinGHProjectionTable

/-! Assemble the OD graph on all presentations in a numbered pool.
The first n slots of the schedule determine every row at length n. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {ω R θ P I Y J₀ X : M.Domain}

theorem gh_project_output_unique {Q e N B D U κ F p W A : M.Domain}
    (index : Fseq_space_d J ω ω I)
    (a : GhProjectOutput Z ω P Q e N B D U κ I F p W)
    (b : GhProjectOutput Z ω P Q e N B D U κ I F p A) : W = A := by
  obtain ⟨_,wf⟩ := a.1.1
  obtain ⟨_,af⟩ := b.1.1
  apply (fn0_function_l K wf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K af).1.1
  intro s μ
  have agree n : GhSlotsAgree (M := M) N n F F := fun _ _ _ _ _ => Iff.rfl
  constructor
  · intro sw
    have si := (wf.bound_l sw).1
    obtain ⟨n,_,sf⟩ := (index s).mp si
    obtain ⟨η,_,sa⟩ := af.2.1 s si
    obtain rfl := gh_project_unique Z (fn0_of_function_l K sf) (agree n) (a.2 s μ sw) (b.2 s η sa)
    exact sa
  · intro sa
    have si := (af.bound_l sa).1
    obtain ⟨n,_,sf⟩ := (index s).mp si
    obtain ⟨η,_,sw⟩ := wf.2.1 s si
    obtain rfl := gh_project_unique Z (fn0_of_function_l K sf) (agree n) (b.2 s μ sa) (a.2 s η sw)
    exact sw

set_predicate GhScheduledMap / ghScheduledMap_m (ω N T) in M :=
  ⟪∀ F W F' W' n s μ η, rd_entry0_sat_l(F,W,T) → rd_entry0_sat_l(F',W',T) →
    Fn0_d(n,ω,s) → GhSlotsAgree(N,n,F,F') →
    rd_entry0_sat_l(s,μ,W) → rd_entry0_sat_l(s,η,W') → GhEqual(μ,η)⟫

set_option maxHeartbeats 3500000 in
theorem gh_project_graph (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ) (pt : M.mem P θ) (index : Fseq_space_d J ω ω I)
    (num : GhNumbered Z θ Y) (oj : Od_d J₀) (ox : Od_d X)
    (fam : GhFamily (M := M) ω P I Y X) :
    ∃ p T C N, M.mem p θ ∧ Fn0_d X C T ∧ Od_d T ∧ Od_d N ∧ GhSchedule (M := M) ω N ∧
      GhScheduledMap (M := M) ω N T ∧ ∀ F W, Rd_entry_d F W T →
        GhPresentation (M := M) ω p I W ∧
        (GhSupported Z ω P F → GhNoWitness (M := M) ω P J₀ F p W) := by
  have hw := real.1
  obtainₛ Q,pair := ⟪ω × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨B,e,bt,oe,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk ω wv
  have bk := ok.transitive ν vk B bv
  have ord := th.1.mem bt
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z (th.1.mem pt)
  have ob := od_ordinal_l Z ord
  obtainₛ D,prod := ⟪ω × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z hw D
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω (th.1.mem pt)) pair)
  have od := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω ord) prod)
  obtain ⟨U,_,ou,join⟩ := gh_join_tree Z hw oP oQ (gh_words_od Z hw oQ space) oj ob oe od (gh_words_od Z hw od words)
  obtain ⟨J₁,gf,onto⟩ := gh_numbered_cover Z real th num
  obtain ⟨p,small,alpha⟩ := gh_pool_alphabet Z real th ad dc pt wk kt gf onto
  obtain ⟨N,on',schedule⟩ := gh_schedule Z hw
  let φ : BinarySchema 11 := ⟨closedₛ ghProjectOutput_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 1) (.bound 12) .newest⟩
  let ρ : Env M 11 := ⟨fun i => [ω,P,Q,e,N,B,D,U,κ,I,p].get i,fun _ => ω⟩
  have sat F W : φ.denote ρ F W ↔ GhProjectOutput Z ω P Q e N B D U κ I F p W := by
    simp only [φ,schema_read,ghProjectOutput_sat_l Z]
    rfl
  have odρ : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases ow (Fin.cases oP (Fin.cases oQ (Fin.cases oe (
      Fin.cases on' (Fin.cases ob (Fin.cases od (Fin.cases ou (
      Fin.cases (od_ordinal_l Z ok) (Fin.cases oi (Fin.cases (od_ordinal_l Z (th.1.mem small)) (fun i => i.elim0)))))))))))
  have good F (fx : M.mem F X) :
      ∃ W, GhProjectOutput Z ω P Q e N B D U κ I F p W ∧
        (GhSupported Z ω P F → GhNoWitness (M := M) ω P J₀ F p W) := by
    obtain ⟨tab,_,rows,_⟩ := (fam F).mp fx
    exact gh_projection_table Z wk pair inj schedule index tab
      (alpha F (fun _ _ su => (tab.bound_l su).2) rows) hw reg weak ord bk space prod words join dc rows
  obtain ⟨C,T,tf,ot,read⟩ := gh_table Z φ hw ρ _ sat ox odρ
    (fun F fx => (good F fx).imp fun _ h => h.1)
    (fun _ _ _ _ => gh_project_output_unique Z index)
  refine ⟨p,T,C,N,small,tf,ot,on',schedule,?_,?_⟩
  · intro F W F' W' n s μ η fw fw' sf agree h k
    exact gh_project_unique Z sf agree (((read F W).mp fw).2.2 s μ h)
      (((read F' W').mp fw').2.2 s η k)
  · intro F W fw
    obtain ⟨fx,h⟩ := (read F W).mp fw
    obtain ⟨W',h',ok'⟩ := good F fx
    obtain rfl := gh_project_output_unique Z index h h'
    exact ⟨h.1,ok'⟩

#print axioms gh_project_output_unique
#print axioms gh_project_graph
end UltimateL.Intro.RankMarker
