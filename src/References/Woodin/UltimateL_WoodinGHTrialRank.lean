import UltimateL_WoodinGHTrialActive

/-! Simultaneous quotient ranks for a tree with empty projection.
One table of ranks works for all one-step extensions, including
when the row table itself is incoherent. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R D U V P θ Q H T X Y S L G A B C I F E N n m i x y a b : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
variable {W t u v s : M.Domain}
    (op : M.IsOrdinal P) (inj : M.IsSetInjectionFromTo J L X w)
variable {J₀ Z₀ q r d k l : M.Domain}
    (idx : Fseq_space_d J w w I) (ff : Fn0_d I X F) (rows : GhRowLaw (M := M) w P F)
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (fg : M.IsSetFunction J G)
    (small : ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S)
variable {κ p z e : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (th : Theta J R θ) (pt : M.mem P θ)
    (bt : M.mem B θ) (injB : M.IsSetInjectionFromTo J e Q B)
    (wk : M.mem w κ) (bk : M.mem B κ) (kt : M.mem κ θ)
    (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z w κ)
    (xf : Fn0_d w w x)

set_predicate GhRankCover / ghRankCover_m (w θ L) in M :=
  ⟪∀ n ∈ w, ∀ t, Fn0_d(n,w,t) → ∃ a ∈ θ, rd_entry0_sat_l(t,a,L)⟫

set_predicate GhTreeRanks / ghTreeRanks_m (w P Q A F κ θ L) in M using Z, Z.1 :=
  ⟪GhRankCover(w,θ,L) ∧ ∀ n m t u V W a b, m ∈ w → Formula.satisfies_isSuccessor_iff(m,n) →
    Fn0_d(n,w,t) → Fn0_d(m,w,u) → t ⊆ u → rd_entry0_sat_l(t,V,F) → rd_entry0_sat_l(u,W,F) →
    rd_entry0_sat_l(t,a,L) → rd_entry0_sat_l(u,b,L) →
    GhActive(m,P,Q,A,u,W) → GhLabelDrop(n,m,P,κ,V,W,a,b)⟫

include dc idx ff rows pair space real ad th pt bt injB wk bk kt reg weak xf in
set_option maxHeartbeats 2400000 in
theorem gh_empty_ranks (tree : Tree_d H A)
    (empty : ∀ y, Fn0_d w w y → ¬ Tp_projection_d J w w Q H A y) :
    ∃ L, GhTreeRanks (M := M) w P Q A F κ θ L := by
  have hw := real.1
  have ok := reg.isCardinal.1
  have ord := th.1.mem bt
  obtainₛ J₀,_rel,guard := ⟪s,t ∈ I | GhEqual(s,s)⟫ using J
  obtainₛ D,prod := ⟪w × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨U,ut,join⟩ := gh_plain_join Z (ω := w) (P := P) (Q := Q) (T := A)
    (J₀ := J₀) (B := B) (e := e) (D := D) (G := G)
  obtain ⟨_,_,big⟩ := gh_alphabet Z hw wk idx ff dc ok rows
  obtain ⟨p,small,alpha⟩ := gh_small_alphabet Z real th pt wk kt idx ff ad big
  obtain ⟨N,_,schedule⟩ := gh_schedule Z hw
  obtain ⟨_,L,lf,src⟩ := gh_plain_sources Z idx hw (P := B) (Q := D) (T := U) (κ := κ)
  obtain ⟨_,E₀,ef,maps⟩ := gh_plain_batch_maps Z wk pair injB schedule idx ff alpha hw
    (D := D) (U := U)
  have assign := gh_batch_assignments Z wk pair injB schedule idx ff alpha hw reg weak ord bk
    src maps lf ef
  obtain ⟨V,W,wf,_,read⟩ := gh_club_table Z hw wk reg assign
  obtain ⟨M₀,_,r⟩ := gh_normalized_prefix_tower Z hw idx wf xf
  have joint := gh_batch_joint Z wk pair injB schedule idx ff alpha hw reg weak ord bk src maps
    assign xf read r prod words ut (fun hit => by
      obtain ⟨y,yf,_,yp⟩ := gh_join_projects Z hw pair space injB prod words join xf hit
      exact empty y yf yp)
  obtain ⟨z,zf,ap⟩ := gh_approx_thread Z hw reg maps assign dc read r wf xf joint
  obtainₛ Y,un := ⟪I ∪ p⟫
  obtainₛ C,_rel',lab := ⟪t,a ∈ Y | ∃ i ∈ w, rd_entry0_sat_l(i,t,N) ∧
    rd_entry0_sat_l(i,a,z)⟫ using J
  refine ⟨C,?_,?_⟩
  · intro n nw t tf
    obtain ⟨i,iw,it⟩ := schedule.2.2.2 n t nw tf
    obtain ⟨a,ap,ia⟩ := zf.2.1 i iw
    exact ⟨a,th.1.transitive p small a ap,(lab t a).mpr
      ⟨(un t).mpr (.inl ((idx t).mpr ⟨n,nw,fn0_function_l K tf⟩)),
        (un a).mpr (.inr ap),i,iw,it,ia⟩⟩
  · intro n m t u μ ν a b mw suc tf uf tu tv uw ta ub active
    obtain ⟨y,yf,cut,_⟩ := ds_extend_l J Z hw mw (fn0_function_l K uf) mw
    have uy := (ds_restrict_iff_l J (fn0_function_l K uf) yf.1).mp cut
    have ty : M.MemberSubset t y := fun d dt => uy d (tu d dt)
    have all : GhGuard (M := M) w J₀ x y := fun k s d kw sf _ df _ => (guard s d).mpr
      ⟨(idx s).mpr ⟨k,kw,fn0_function_l K sf⟩,(idx d).mpr ⟨k,kw,fn0_function_l K df⟩,rfl⟩
    obtain ⟨_,_,i,iw,it,ia⟩ := (lab t a).mp ta
    obtain ⟨_,_,j,jw,ju,jb⟩ := (lab u b).mp ub
    exact gh_batch_drop Z injB schedule ff hw ok space tree prod words join (fn0_of_function_l K yf)
      all zf ap suc mw tf ty tv uf uy uw ⟨i,iw,t,tf,ty,it,ia⟩ ⟨j,jw,u,uf,uy,ju,jb⟩ active

#print axioms gh_empty_ranks
end UltimateL.Intro.RankMarker
