import UltimateL_WoodinGHSelectTemplate
import UltimateL_WoodinGHLeftmostOD

/-! The finite attempt tree of Steel §7 for a fixed real test point. Each node
only requires a presentation agreeing on the displayed slots and satisfying
the finitely many displayed adjacent quotient drops. Its trial presentation
may change with the node and need not satisfy the original test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate Gh72Letter / gh72Letter_m (b i U a) in M :=
  ⟪∃ v, rd_entry0_sat_l(i,v,b) ∧ kpair0_sat_l(v,U,a)⟫

set_predicate Gh72Record / gh72Record_m (N b k G u) in M :=
  ⟪∀ i ∈ k, ∀ s U a, rd_entry0_sat_l(i,s,N) → Gh72Letter(b,i,U,a) →
    rd_entry0_sat_l(s,U,G) ∧ rd_entry0_sat_l(i,a,u)⟫

set_option maxHeartbeats 2800000 in
set_predicate Gh72Trial / gh72Trial_m (w N X q T κ Q B p x k b) in M using Z, Z.1 :=
  ⟪∃ G ∈ X, ∃ A u, rd_entry0_sat_l(G,A,T) ∧ Fn0_d(k,p,u) ∧ Gh72Record(N,b,k,G,u) ∧
    GhLabelRun(w,q,κ,Q,B,A,x,u)⟫

set_option maxHeartbeats 3000000 in
set_predicate Gh72Tree / gh72Tree_m (w N X q T κ Q B p x DP H S) in M using Z, Z.1 :=
  ⟪∀ b, b ∈ S ↔ b ∈ H ∧ ∀ k ∈ w, ∀ v, Fn0_d(k,DP,v) → v ⊆ b →
    Gh72Trial(w,N,X,q,T,κ,Q,B,p,x,k,v)⟫

variable {w N X q T κ Q B p x DP H S I D P θ E : M.Domain}
variable (hw : M.IsOmega w) (idx : Fseq_space_d J w w I) (enum : GhEnumeration (M:=M) w N)
    (prod : M.IsCartesianProduct J DP D p) (fs : Fseq_space_d J w DP H)
    (fam : GhFamily (M:=M) w P I D X) (tr : GhContinuousMap Z w θ I X q T E)

include Z in
set_option maxHeartbeats 3500000 in
theorem gh_steel_finite_attempt_tree (w N X q T κ Q B p x DP H : M.Domain) :
    ∃ S, Tree_d H S ∧ Gh72Tree (M:=M) w N X q T κ Q B p x DP H S := by
  obtainₛ S,law := ⟪b ∈ H | ∀ k ∈ w, ∀ v, Fn0_d(k,DP,v) → v ⊆ b →
    Gh72Trial(w,N,X,q,T,κ,Q,B,p,x,k,v)⟫
  exact ⟨S,⟨fun _ h => ((law _).mp h).1,fun _ h a ah sub =>
    (law a).mpr ⟨ah,fun k kw v vf va => ((law _).mp h).2 k kw v vf (fun i hi => sub i (va i hi))⟩⟩,law⟩

include Z in
private theorem letter_unique {k C b i U a V d : M.Domain} (bf : Fn0_d k C b)
    (u : Gh72Letter (M:=M) b i U a) (v : Gh72Letter (M:=M) b i V d) : U=V ∧ a=d := by
  obtain ⟨l,il,lu⟩ := u
  obtain ⟨h,ih,hv⟩ := v
  obtain rfl := (fn0_function_l K bf).1.2 _ _ _ il ih
  exact kpair_injective_l M lu hv

private theorem letter_restrict {k b v i U a : M.Domain} (cut : M.IsRestrictionOf J v b k) (ik : M.mem i k)
    (h : Gh72Letter (M:=M) b i U a) : Gh72Letter (M:=M) v i U a := by
  obtain ⟨l,il,lu⟩ := h
  exact ⟨l,(cut.2 i l).mpr ⟨ik,il⟩,lu⟩

include prod in
private theorem letter_exists {b i : M.Domain} (bf : Fn0_d w DP b) (iw : M.mem i w) :
    ∃ U a, M.mem U D ∧ M.mem a p ∧ Gh72Letter (M:=M) b i U a := by
  obtain ⟨v,vc,iv⟩ := bf.2.1 i iw
  obtain ⟨U,ud,a,ap,h⟩ := (prod v).mp vc
  exact ⟨U,a,ud,ap,v,iv,h⟩

include Z hw fs in
private theorem stage {b} (tree : Gh72Tree (M:=M) w N X q T κ Q B p x DP H S)
    (bf : Fn0_d w DP b) (br : Branch_d H S b) {k} (kw : M.mem k w) :
    ∃ G, M.mem G X ∧ ∃ A u, Rd_entry_d G A T ∧ Fn0_d k p u ∧
      Gh72Record (M:=M) N b k G u ∧ GhLabelRun (M:=M) w q κ Q B A x u := by
  obtain ⟨v,vf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) kw
  have sub := (ds_restrict_iff_l J vf (fn0_function_l K bf).1).mp cut
  have bv := br v ((fs v).mpr ⟨k,kw,vf⟩) sub
  obtain ⟨G,gx,A,u,ga,uf,record,run⟩ := ((tree v).mp bv).2 k kw v (fn0_of_function_l K vf) (fun _ h => h)
  exact ⟨G,gx,A,u,ga,uf,fun i ik s U a is' h => record i ik s U a is' (letter_restrict Z cut ik h),run⟩

set_predicate Gh72InputRow / gh72InputRow_m (w N b s U) in M :=
  ⟪∃ i ∈ w, rd_entry0_sat_l(i,s,N) ∧ ∃ a, Gh72Letter(b,i,U,a)⟫

set_predicate Gh72Rank / gh72Rank_m (b i a) in M :=
  ⟪∃ U, Gh72Letter(b,i,U,a)⟫

set_option maxHeartbeats 2800000 in
include Z hw idx enum prod fs fam in
private theorem attemptDecode {b} (tree : Gh72Tree (M:=M) w N X q T κ Q B p x DP H S)
    (bf : Fn0_d w DP b) (br : Branch_d H S b) :
    ∃ F t, Fn0_d I D F ∧ Fn0_d w p t ∧
      (∀ s U, Rd_entry_d s U F ↔ M.mem s I ∧ Gh72InputRow (M:=M) w N b s U) ∧
      (∀ i a, Rd_entry_d i a t ↔ M.mem i w ∧ Gh72Rank (M:=M) b i a) := by
  have ord := hw.isOrdinal K
  obtainₛ (point) F,ff,read := ⟪s ∈ I ↦ U ∈ D | Gh72InputRow(w,N,b,s,U)⟫ using J
  case value =>
    intro s si
    obtain ⟨n,nw,sf⟩ := (idx s).mp si
    obtain ⟨i,iw,is'⟩ := enum.2.2.2 n s nw (fn0_of_function_l K sf)
    obtain ⟨U,a,ud,_,iu⟩ := letter_exists Z prod bf iw
    refine ⟨U,ud,⟨i,iw,is',a,iu⟩,?_⟩
    rintro V ⟨j,jw,js,d,jv⟩
    obtain ⟨i',ss,iw'⟩ := hw.1.2 i iw
    obtain ⟨j',tt,jw'⟩ := hw.1.2 j jw
    obtain ⟨k,kw,ik,jk⟩ := gh_max_nat Z ord iw' jw'
    obtain ⟨G,gx,_,u,_,_,rec,_⟩ := stage Z hw fs tree bf br kw
    exact (fn0_function_l K ((fam G).mp gx).1).1.2 _ _ _
      (rec i (ik i ss.predecessor_mem) s U a is' iu).1 (rec j (jk j tt.predecessor_mem) s V d js jv).1
  obtainₛ (point) t,tf,rt := ⟪i ∈ w ↦ a ∈ p | Gh72Rank(b,i,a)⟫ using J
  case value =>
    intro i iw
    obtain ⟨U,a,_,ap,iu⟩ := letter_exists Z prod bf iw
    exact ⟨a,ap,⟨U,iu⟩,fun d ⟨V,iv⟩ => (letter_unique Z bf iu iv).2⟩
  exact ⟨F,t,fn0_of_function_l K ff,fn0_of_function_l K tf,read,rt⟩

include hw idx enum prod fs fam tr in
set_option maxHeartbeats 3100000 in
/-- Any internal branch of the finite attempt tree decodes one full legal
homogeneity system together with a single ordinal sequence of descending
quotient labels for the operator output. The node tests do not require
a previous system whose output already has an infinite descending sequence. -/
theorem gh_steel_finite_attempt_decode {b}
    (tree : Gh72Tree (M:=M) w N X q T κ Q B p x DP H S)
    (xf : Fn0_d w w x) (bf : Fn0_d w DP b) (br : Branch_d H S b) :
    ∃ F t, GhCandidate (M:=M) w X q T κ Q B p x F t ∧
      (∀ s U, Rd_entry_d s U F ↔ M.mem s I ∧ Gh72InputRow (M:=M) w N b s U) ∧
      (∀ i a, Rd_entry_d i a t ↔ M.mem i w ∧ Gh72Rank (M:=M) b i a) := by
  obtain ⟨F,t,ff,tf,read,ranks⟩ := attemptDecode Z hw idx enum prod fs fam tree bf br
  have ord := hw.isOrdinal K
  have approx (n : M.Domain) (nw : M.mem n w) :
      ∃ G, M.mem G X ∧ ∃ A u, Rd_entry_d G A T ∧ GhPrefixSlots (M:=M) N n F G ∧
        GhAgree n t u ∧ GhLabelRun (M:=M) w q κ Q B A x u := by
    obtain ⟨j,jw,bnd⟩ := gh_prefix_bound Z hw idx enum n nw
    obtain ⟨k,kw,nk,jk⟩ := gh_max_nat Z ord nw jw
    obtain ⟨G,gx,A,u,ga,uf,rec,run⟩ := stage Z hw fs tree bf br kw
    let gf := (fn0_function_l K ((fam G).mp gx).1)
    refine ⟨G,gx,A,u,ga,?_,?_,run⟩
    · intro i in' s is' v U vs
      have showAt (vi : M.mem v I) : ∃ V, Rd_entry_d v V F ∧ Rd_entry_d v V G := by
        obtain ⟨h,hj,hv⟩ := bnd i in' s is' v vi vs
        have hk := jk h hj
        have hw' := ord.transitive k kw h hk
        obtain ⟨V,a,_,_,hit⟩ := letter_exists Z prod bf hw'
        exact ⟨V,(read v V).mpr ⟨vi,h,hw',hv,a,hit⟩,(rec h hk v V a hv hit).1⟩
      constructor
      · intro vu
        obtain ⟨V,vf,vg⟩ := showAt (ff.bound_l vu).1
        exact (fn0_function_l K ff).1.2 _ _ _ vf vu ▸ vg
      · intro vu
        obtain ⟨V,vf,vg⟩ := showAt (gf.input_mem_of_pairMember vu)
        exact gf.1.2 _ _ _ vg vu ▸ vf
    · intro i in' a
      have iw := ord.transitive n nw i in'
      obtain ⟨s,_,is'⟩ := (gh_lookup Z idx enum).1 i iw
      obtain ⟨U,c,_,_,h⟩ := letter_exists Z prod bf iw
      have ir := (ranks i c).mpr ⟨iw,U,h⟩
      have iu := (rec i (nk i in') s U c is' h).2
      exact ⟨fun ia => (fn0_function_l K tf).1.2 _ _ _ ir ia ▸ iu,
        fun ia => (fn0_function_l K uf).1.2 _ _ _ iu ia ▸ ir⟩
  have fx := gh_family_closed Z hw idx enum fam ff (by
    intro n nw
    obtain ⟨G,gx,_,_,_,same,_⟩ := approx n nw
    exact ⟨G,gx,same⟩)
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  refine ⟨F,t,⟨fx,tf,A,fa,?_⟩,read,ranks⟩
  intro n m s r U V a d suc sf sx rf rx su rv na md active
  have mw := (tf.bound_l md).1
  obtain ⟨i,iw,row⟩ := gh_slot_of_word hw enum mw rf
  obtain ⟨j,jw,modulus⟩ := tr.2 N enum i iw
  obtain ⟨l,sl,lw⟩ := hw.1.2 m mw
  obtain ⟨k,kw,jk,lk⟩ := gh_max_nat Z ord jw lw
  obtain ⟨G,_,A',u,ga,agree,rk,run⟩ := approx k kw
  have same := row A A' (modulus F A G A' fa ga (gh_slots_down jk agree))
  have mk := lk m sl.predecessor_mem
  have nk := (ord.mem kw).transitive m mk n suc.predecessor_mem
  have sr := gh_word_cut Z sf rf (fn0_function_l K xf).1 sx rx ((ord.mem mw).transitive.memberSubset suc.predecessor_mem)
  exact run n m s r U V a d suc sf sx rf rx ((same s U sr).mp su) ((same r V (fun _ h => h)).mp rv)
    ((rk n nk a).mp na) ((rk m mk d).mp md) active

include hw idx enum prod fam in
set_option maxHeartbeats 2300000 in
theorem gh_steel_finite_attempt_encode
    (tree : Gh72Tree (M:=M) w N X q T κ Q B p x DP H S) {G t}
    (good : GhCandidate (M:=M) w X q T κ Q B p x G t) :
    ∃ b, Fn0_d w DP b ∧ Branch_d H S b := by
  obtain ⟨gx,tf,A,ga,run⟩ := good
  have gf := ((fam G).mp gx).1
  have scan := gh_lookup Z idx enum
  obtainₛ (point) C,cf,row := ⟪i ∈ w ↦ U ∈ D | ∃ s, rd_entry0_sat_l(i,s,N) ∧ rd_entry0_sat_l(s,U,G)⟫ using J
  case value =>
    intro i iw
    obtain ⟨s,si,is'⟩ := scan.1 i iw
    obtain ⟨U,ud,su⟩ := gf.2.1 s si
    refine ⟨U,ud,⟨s,is',su⟩,?_⟩
    rintro V ⟨v,iv,vu⟩
    obtain rfl := scan.2 i s v is' iv
    exact (fn0_function_l K gf).1.2 _ _ _ su vu
  obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z prod (fn0_of_function_l K cf) tf
  refine ⟨b,bf,fun r rh rb => (tree r).mpr ⟨rh,?_⟩⟩
  intro k kw v _ vr
  obtain ⟨u,uf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K tf) kw
  refine ⟨G,gx,A,u,ga,fn0_of_function_l K uf,?_,?_⟩
  · intro i ik s U a is' letter
    obtain ⟨l,⟨p',pair',pl⟩,lu⟩ := letter
    have il : Rd_entry_d i l b := ⟨p',pair',rb p' (vr p' pl)⟩
    obtain ⟨V,d,iv,id',h⟩ := (zip i l).mp il
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h lu
    obtain ⟨_,v,iv,vu⟩ := (row i V).mp iv
    exact ⟨(scan.2 i v s iv is') ▸ vu,(cut.2 i d).mpr ⟨ik,id'⟩⟩
  · intro n m s l U V a d suc sf sx lf lx su lv na md
    exact run n m s l U V a d suc sf sx lf lx su lv ((cut.2 n a).mp na).2 ((cut.2 m d).mp md).2

open InnerModel.Relative UltimateL.Intro.WeakCollapse
set_option maxHeartbeats 3700000 in
/-- The actual projective matrix of the test, at the specified real z.
The tree is built without a test-passing system. Its ill-foundedness is
equivalent to realizability by the specified bounded family. -/
theorem gh_steel_attempt_for_matrix {w R θ P I D X x f g z : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pt : M.mem P θ) (index : Fseq_space_d J w w I) (ox : Od_d X)
    (cover : GhPoolCover Z R X) (fam : GhFamily (M:=M) w P I D X)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) (zr : M.mem z R)
    (ox' : Od_d x) (of' : Od_d f) (og : Od_d g) (φ : Rt_form_m 4) :
    ∃ p DP H S, M.mem p θ ∧ M.IsCartesianProduct J DP D p ∧ Fseq_space_d J w DP H ∧ Tree_d H S ∧
      ((∃ b, Fn0_d w DP b ∧ Branch_d H S b) ↔
        ∃ F Y, M.mem F X ∧ GhAcceptedSet (M:=M) w R P F Y ∧ Rt_truth_d Y R φ (fun i => [z,x,f,g].get i)) := by
  obtain ⟨q,T,E,tr,law⟩ := gh_four_tests Z real ad dc th pt index ox cover fam xr fr gr ox' of' og (.neg φ)
  obtain ⟨κ,_,p,small,Q,B,_p,_space,flip,_⟩ := gh_flip_family Z real ad dc th tr.1.1 index
    (gh_numbered_cover Z real th tr.1.2.2.2.1)
  obtainₛ DP,pair := ⟪D × p⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z real.1 DP
  obtain ⟨N,_,enum⟩ := gh_schedule Z real.1
  obtain ⟨S,tree,tests⟩ := gh_steel_finite_attempt_tree Z w N X q T κ Q B p z DP H
  have zf := fn0_of_function_l K ((real.2 z).mp zr)
  have eq {F Y} (fx : M.mem F X) (rd : GhAcceptedSet (M:=M) w R P F Y) :
      (∃ t, GhCandidate (M:=M) w X q T κ Q B p z F t) ↔ Rt_truth_d Y R φ (fun i => [z,x,f,g].get i) := by
    obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
    obtain ⟨af,pres⟩ := tr.1.2.2.2.2.2 F A fa
    obtain ⟨L,h⟩ := flip A (fun _ _ su => (af.bound_l su).2) pres
    exact (gh_candidate_run Z real.1 zf h fa tr).trans ((not_congr (law F fx Y rd z zr)).trans Classical.not_not)
  refine ⟨p,DP,H,S,small,pair,space,tree,?_⟩
  constructor
  · rintro ⟨b,bf,br⟩
    obtain ⟨F,t,good,_,_⟩ := gh_steel_finite_attempt_decode Z real.1 index enum pair space fam tr tests zf bf br
    obtain ⟨get,read⟩ := gh_accepted_sets Z w R P
    exact ⟨F,get F,good.1,read F,(eq good.1 (read F)).mp ⟨t,good⟩⟩
  · rintro ⟨F,Y,fx,rd,h⟩
    obtain ⟨t,good⟩ := (eq fx rd).mpr h
    exact gh_steel_finite_attempt_encode Z real.1 index enum pair fam tests good

/-- Nonemptiness of this very tree may be checked in a larger same-ordinal
universe (or forcing extension) via the image tree. Mere nonemptiness of
every finite level is not the premise. -/
theorem gh_steel_attempt_branch_reflect {V : Structure.{0}} (C : V.Models ZF) (e : FullMap M V)
    {w DP H S : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w) (fs : Fseq_space_d J w DP H)
    (tree : Tree_d H S) (hit : ∃ b, Fn0_d (e.map w) (e.map DP) b ∧ Branch_d (e.map H) (e.map S) b) :
    ∃ b, Fn0_d w DP b ∧ Branch_d H S b := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨α,F,rank⟩ := tree_rank_l Z hw dc fs tree (fun b bf br =>
    no ⟨b,fn0_of_function_l K bf,br⟩)
  have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP C) hw
  obtain ⟨b,bf,br⟩ := hit
  exact (image_tree_rank_l Z C e.map e.inj e.full rank).no_branch_l C he
    (image_fseq_l Z C e.map e.inj e.full hw he fs) (image_tree_l e.map e.inj e.full tree)
    (fn0_function_l (ZF.modelsKP C) bf) br

#print axioms gh_steel_attempt_branch_reflect

#print axioms gh_steel_finite_attempt_encode
#print axioms gh_steel_attempt_for_matrix


include Z hw in
set_option maxHeartbeats 3500000 in
theorem gh_steel_finite_attempt_tree_od
    (od : ∀ i : Fin 12, Od_d ([w,N,X,q,T,κ,Q,B,p,x,DP,H].get i))
    (tree : Gh72Tree (M:=M) w N X q T κ Q B p x DP H S) : Od_d S := by
  let φ : UnarySchema 12 := ⟨closedₛ gh72Tree_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest⟩
  let ρ : Env M 12 := ⟨fun i => [w,N,X,q,T,κ,Q,B,p,x,DP,H].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ od
  intro A
  have eq : φ.denote ρ A ↔ Gh72Tree (M:=M) w N X q T κ Q B p x DP H A := by
    simp only [φ,schema_eval,gh72Tree_sat_l Z]
    rfl
  exact eq.trans ⟨fun h => Z.1.eq_of_same_members A S (fun b => (h b).trans (tree b).symm),
    fun h => h.symm ▸ tree⟩

#print axioms gh_steel_finite_attempt_tree_od

#print axioms gh_steel_finite_attempt_tree
#print axioms gh_steel_finite_attempt_decode

end UltimateL.Intro.RankMarker
