import UltimateL_WoodinGHWilsonRanks

/-! A tower with a joint thread rules out a continuous ranking
of its legal histories. This direction uses ZF and DC only. -/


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

variable (yf : Fn0_d w w y)
    (atY : GhAt (M := M) w y F N) (coh : GhCoherentLaw (M := M) P N)
    (sec : GhSectionLaw (M := M) w P Q T x N)

variable (nf : Fn0_d w X N)

include Z atY coh sec nf in
theorem gh_read_legal (n : M.Domain) (ty : M.MemberSubset t y) :
    GhLegalHistory (M := M) w P Q T x F n t := by
  intro i iw _ u V uf ut uv
  have iv := (atY i V).mpr ⟨iw,u,uf,fun a au => ty a (ut a au),uv⟩
  refine ⟨?_,?_⟩
  · obtain ⟨E,W,X,s,iw',ew,xs,sf,sx,law⟩ := sec i iw
    obtain rfl := (fn0_function_l K nf).1.2 _ _ _ iv iw'
    refine ⟨s,sf,sx,E,ew,?_⟩
    intro v ve
    obtain ⟨vx,h⟩ := (law v).mp ve
    exact ⟨(xs v).mp vx,h⟩
  · intro j jw ji v W vf vu vw
    exact coh j i W V ((atY j W).mpr ⟨jw,v,vf,fun a av => ty a (ut a (vu a av)),vw⟩) iv ji

include hw dc yf in
theorem gh_follow_rank (rank : GhRankCover (M := M) w θ L) :
    ∃ h, Fn0_d w θ h ∧ ∀ i a, Rd_entry_d i a h →
      ∃ t, Fn0_d i w t ∧ M.MemberSubset t y ∧ Rd_entry_d t a L := by
  obtainₛ B,un := ⟪w ∪ θ⟫
  obtainₛ C,_rel,read := ⟪i,a ∈ B | ∃ t, Fn0_d(i,w,t) ∧ t ⊆ y ∧ rd_entry0_sat_l(t,a,L)⟫ using J
  have total i (iw : M.mem i w) : ∃ a, M.mem a θ ∧ Rd_entry_d i a C := by
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) iw
    obtain ⟨a,at',ta⟩ := rank i iw t (fn0_of_function_l K tf)
    exact ⟨a,at',(read i a).mpr ⟨(un i).mpr (.inl iw),(un a).mpr (.inr at'),t,
      fn0_of_function_l K tf,(ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc,ta⟩⟩
  obtain ⟨h,hf,pick⟩ := dc_uniformize_l Z hw dc total
  exact ⟨h,hf,fun i a ia => ((read i a).mp (pick i a ia)).2.2⟩

include hw dc in
set_option maxHeartbeats 1000000 in
theorem gh_ranked_pool_bad (pool : GhCountedPool (M := M) w X)
    (ranks : GhRanksForPool Z w P Q T x X κ θ) :
    ¬ ∃ N, GhPoolTower (M := M) w P Q T X x N := by
  rintro ⟨N,nf,good,coh,sec,joint⟩
  obtain ⟨L,lf,uniq⟩ := pool
  have inj : M.IsSetInjectionFromTo J L X w := ⟨fn0_function_l K lf,uniq⟩
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z hw w
  obtain ⟨F,ff,rows,read⟩ := gh_decode_table Z hw idx inj nf good
  obtain ⟨y,yf,atY⟩ := gh_encode_tower Z hw inj nf good ff read
  obtain ⟨C,cover,drop⟩ := ranks I F idx ff rows
  obtain ⟨h,hf,follow⟩ := gh_follow_rank Z hw dc yf cover
  refine gh_complete_no_labels Z hw dc nf (fun i V iv => ?_) coh joint hf (κ := κ) ?_
  · obtain ⟨Y,ys,u,_⟩ := good i V iv
    exact ⟨Y,ys,u.1⟩
  intro n m V W a b suc nv mw na mb
  obtain ⟨t,tf,ty,ta⟩ := follow n a na
  obtain ⟨u,uf,uy,ub⟩ := follow m b mb
  have row i d r (id' : Rd_entry_d i d N) (rf : Fn0_d i w r) (ry : M.MemberSubset r y) :
      Rd_entry_d r d F := by
    obtain ⟨_,s,sf,sy,sd⟩ := (atY i d).mp id'
    have f := (fn0_function_l K yf).1
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K rf) f).mpr ry).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K sf) f).mpr sy)
    exact sd
  have tu := gh_word_cut Z tf uf (fn0_function_l K yf).1 ty uy (fun i hi => (suc i).mpr (.inl hi))
  exact drop n m t u V W a b (nf.bound_l mw).1 suc tf uf tu (row n V t nv tf ty)
    (row m W u mw uf uy) ta ub (gh_read_legal Z atY coh sec nf m uy)

#print axioms gh_read_legal
#print axioms gh_follow_rank
#print axioms gh_ranked_pool_bad
end UltimateL.Intro.RankMarker
