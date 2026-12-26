import UltimateL_TdMeasuredPresentation
import UltimateL_WoodinGHSteelHomWitnessPullback
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! At real-prefix length (k), the (k)-th coordinate of an orbit
word is distributed by the next measure. Test the predecessor of that
coordinate at the current prefix. The corrected tree and the original
representation use the same measures, not a replacement acceptance
test. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ShiftedWord / shiftedWord_m (w labels supports p q) in M :=
  ⟪(∀ k j a b, KP.succ0_sat_l(j,k) → SupportedRight(q,k,a) →
      SupportedRight(q,j,b) → rd_entry0_sat_l(b,a,p)) ∧
    (∀ k n s a b L, SupportedRight(q,k,a) → rd_entry0_sat_l(n,s,labels) →
      fn0_sat_l(k,w,s) → (∀ i x, rd_entry0_sat_l(i,x,s) → SupportedLeft(q,i,x)) →
      rd_entry0_sat_l(n,L,supports) → rd_entry0_sat_l(a,b,p) → b ∈ L)⟫

theorem ShiftedWord.subset {w labels supports p q t : M.Domain}
    (good : ShiftedWord (M:=M) w labels supports p q) (sub : M.MemberSubset t q) :
    ShiftedWord (M:=M) w labels supports p t := by
  have lift {k r} (edge : Rd_entry_d k r t) : Rd_entry_d k r q := by
    obtain ⟨z,hz,h⟩ := edge
    exact ⟨z,hz,sub z h⟩
  have right {k a} (h : SupportedRight (M:=M) t k a) : SupportedRight (M:=M) q k a := by
    obtain ⟨p,x,hp,ha⟩ := h
    exact ⟨p,x,lift hp,ha⟩
  refine ⟨fun k j a b sj ka jb => good.1 k j a b sj (right ka) (right jb),?_⟩
  intro k n s a b L ka ns fs onPrefix nl ab
  refine good.2 k n s a b L (right ka) ns fs ?_ nl ab
  intro i x ix
  obtain ⟨p,a,ip,pa⟩ := onPrefix i x ix
  exact ⟨p,a,lift ip,pa⟩

include Z in
theorem exists_shifted_supported_tree (w labels supports p F : M.Domain) :
    ∃ T, Tree_d F T ∧ ∀ q, M.mem q T ↔ M.mem q F ∧ ShiftedWord (M:=M) w labels supports p q := by
  obtainₛ T,nodes := ⟪q ∈ F | ShiftedWord(w,labels,supports,p,q)⟫
  exact ⟨T,⟨fun q h => ((nodes q).mp h).1,
    fun q hq t ht sub => (nodes t).mpr ⟨ht,((nodes q).mp hq).2.subset sub⟩⟩,nodes⟩

set_predicate OrbitLinks / orbitLinks_m (W p n) in M :=
  ⟪∀ g a v k j u t, rd_entry0_sat_l(n,g,W) → rd_entry0_sat_l(a,v,g) →
    KP.succ0_sat_l(j,k) → rd_entry0_sat_l(k,u,v) → rd_entry0_sat_l(j,t,v) →
      rd_entry0_sat_l(t,u,p)⟫

set_predicate OrbitHits / orbitHits_m (W p labels H n a) in M :=
  ⟪∀ g v k t b l L, rd_entry0_sat_l(n,g,W) → rd_entry0_sat_l(a,v,g) →
    rd_entry0_sat_l(k,t,v) → rd_entry0_sat_l(t,b,p) →
    rd_entry0_sat_l(k,l,labels) → rd_entry0_sat_l(l,L,H) → b ∈ L⟫

section Orbit
variable {w X W p : M.Domain} (hw : M.IsOmega w) (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ n, M.mem n w → ∃ g, IsOrbitSlice_d X W n g)
    (step : ∀ k sk gk gsk, M.mem k w → M.mem sk w → M.SuccessorOf sk k →
      IsOrbitSlice_d X W k gk → IsOrbitSlice_d X W sk gsk →
      ∀ a v, Rd_entry_d a v gsk ↔ M.mem a X ∧ ∃ y r,
        Rd_entry_d a y p ∧ Rd_entry_d y r gk ∧ OrbitSnoc_d K k r a v)

include seq slices in
private theorem slice_at {n g} (nw : M.mem n w) (ng : Rd_entry_d n g W) :
    IsOrbitSlice_d X W n g := by
  obtain ⟨a,sa⟩ := slices n nw
  exact (seq.2.1.2 _ _ _ sa.1 ng) ▸ sa

include seq slices in
private theorem slice_value {n g a v} (nw : M.mem n w)
    (ng : Rd_entry_d n g W) (av : Rd_entry_d a v g) : Fn0_d n X v := by
  obtain ⟨_,words,fn⟩ := (slice_at Z seq slices nw ng).2
  exact (words v).mp (fn.bound_l av).2

include seq slices step in
private theorem orbit_last {n k g a v} (nw : M.mem n w) (kw : M.mem k w)
    (succ : M.SuccessorOf n k) (ng : Rd_entry_d n g W) (av : Rd_entry_d a v g) :
    Rd_entry_d k a v := by
  obtain ⟨b,sb⟩ := slices k kw
  obtain ⟨_,_,r,_,_,snoc⟩ := (step k n b g kw nw succ sb (slice_at Z seq slices nw ng) a v).mp av
  exact (snoc.1 k a).mpr (.inr ⟨rfl,rfl⟩)

include hw seq slices step in
theorem shifted_orbit_links : ∀ n, M.mem n w → OrbitLinks (M:=M) W p n := by
  have ow := hw.isOrdinal K
  apply hw.induction (fun n => OrbitLinks (M:=M) W p n)
  · obtainₛ A,read := ⟪n ∈ w | OrbitLinks(W,p,n)⟫
    exact ⟨A,read⟩
  · intro z ze g a v k j u t zg av _ ku _
    have zw : M.mem z w := by
      obtain ⟨e,empty,ew⟩ := hw.1.1
      exact (Z.1.eq_of_same_members e z fun y => iff_of_false (empty y) (ze y)) ▸ ew
    exact (ze k ((slice_value Z seq slices zw zg av).bound_l ku).1).elim
  · intro n nw ih sn succ g a v k j u t sg av sj ku jt
    obtain ⟨sn',succ',snw⟩ := hw.1.2 n nw
    have snw : M.mem sn w := (succ'.eq Z.1 succ) ▸ snw
    obtain ⟨h,sh⟩ := slices n nw
    obtain ⟨_,b,r,ab,br,tail⟩ := (step n sn h g nw snw succ sh (slice_at Z seq slices snw sg) a v).mp av
    have fr := slice_value Z seq slices nw sh.1 br
    have fv := slice_value Z seq slices snw sg av
    rcases (tail.1 j t).mp jt with jr | last
    · have jn := (fr.bound_l jr).1
      have kn := (ow.mem nw).transitive j jn k sj.predecessor_mem
      exact ih h b r k j u t sh.1 br sj ((tail.1 k u).mp ku |>.resolve_right
        (fun e => KP.mem_irrefl_d K n (e.1 ▸ kn))) jr
    · obtain ⟨eqj,eqt⟩ := last
      subst j
      subst t
      have kn := sj.predecessor_mem
      have kw := ow.transitive n nw k kn
      have kb := orbit_last Z seq slices step nw kw sj sh.1 br
      have eq := unique_edge fv ku ((tail.1 k b).mpr (.inl kb))
      exact eq ▸ ab

end Orbit


set_predicate OrbitLarge / orbitLarge_m (W p labels H X F n) in M :=
  ⟪∀ μ, rd_entry0_sat_l(n,μ,F) → ∃ B ∈ μ, B ⊆ X ∧
    ∀ a ∈ B, OrbitHits(W,p,labels,H,n,a)⟫

section Large
variable {w X W p : M.Domain} (hw : M.IsOmega w) (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ n, M.mem n w → ∃ g, IsOrbitSlice_d X W n g)
    (step : ∀ k sk gk gsk, M.mem k w → M.mem sk w → M.SuccessorOf sk k →
      IsOrbitSlice_d X W k gk → IsOrbitSlice_d X W sk gsk →
      ∀ a v, Rd_entry_d a v gsk ↔ M.mem a X ∧ ∃ y r,
        Rd_entry_d a y p ∧ Rd_entry_d y r gk ∧ OrbitSnoc_d K k r a v)

include hw seq slices step in
/-- Each canonical orbit section hits all predecessor-shifted support
requirements on one actual large set. The induction uses two large
sets at each internal successor, not any external finite enumeration. -/
theorem shifted_orbit_hits_large {L H F B C S : M.Domain}
    (fl : Fn0_d w B L) (fh : Fn0_d B C H) (fμ : Fn0_d w S F) (fp : Fn0_d X X p)
    (filters : ∀ n μ, Rd_entry_d n μ F → FilterZF.Maximal_d (ℳ:=M) X μ)
    (projects : ∀ n m μ ν, M.mem n w → M.mem m w → M.SuccessorOf m n →
      Rd_entry_d n μ F → Rd_entry_d m ν F → Projects μ ν p)
    (supports : ∀ k l A μ, Rd_entry_d k l L → Rd_entry_d l A H → Rd_entry_d k μ F → M.mem A μ) :
    ∀ n, M.mem n w → OrbitLarge (M:=M) W p L H X F n := by
  have ow := hw.isOrdinal K
  apply hw.induction (fun n => OrbitLarge (M:=M) W p L H X F n)
  · obtainₛ A,read := ⟪n ∈ w | OrbitLarge(W,p,L,H,X,F,n)⟫
    exact ⟨A,read⟩
  · intro z empty μ eμ
    have zw := (fμ.bound_l eμ).1
    refine ⟨X,(filters z μ eμ).1.2.1,fun _ h => h,?_⟩
    intro a _ g v k t b l A zg av kt _ _ _
    exact (empty k ((slice_value Z seq slices zw zg av).bound_l kt).1).elim
  · intro n nw ih sn succ ν eν
    have snw := (fμ.bound_l eν).1
    obtain ⟨μ,_,eμ⟩ := fμ.2.1 n nw
    obtain ⟨Y,yμ,_,old⟩ := ih μ eμ
    obtain ⟨l,lB,nl⟩ := fl.2.1 n nw
    obtain ⟨A,_,lA⟩ := fh.2.1 l lB
    have aμ := supports n l A μ nl lA eμ
    let f := (filters sn ν eν).1
    obtain ⟨D,dν,pre⟩ := projects n sn μ ν nw snw succ eμ eν Y yμ
    obtain ⟨E,eν',last⟩ := projects n sn μ ν nw snw succ eμ eν A aμ
    obtain ⟨R,rν,rd,re⟩ := f.2.2.2 D E dν eν'
    refine ⟨R,rν,f.1 R rν,?_⟩
    intro a ar g v k t b l' A' gsn av kt tb kl' lA'
    obtain ⟨g₀,sg₀⟩ := slices n nw
    obtain ⟨_,y,u,ay,yu,snoc⟩ :=
      (step n sn g₀ g nw snw succ sg₀ (slice_at Z seq slices snw gsn) a v).mp av
    rcases (snoc.1 k t).mp kt with cut | tail
    · obtain ⟨y',yy,ay'⟩ := pre a (rd a ar)
      have eq := unique_edge fp ay' ay
      subst y'
      exact old y yy g₀ u k t b l' A' sg₀.1 yu cut tb kl' lA'
    · obtain ⟨eqk,eqt⟩ := tail
      subst k
      subst t
      obtain ⟨y',aY,ay'⟩ := last a (re a ar)
      obtain rfl := unique_edge fp ay' tb
      obtain rfl := unique_edge fl kl' nl
      obtain rfl := unique_edge fh lA' lA
      exact aY
end Large



section Sound
variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZC)

include C in
/-- A branch of the shifted tree gives the coherent point thread in
the original rejection argument after applying the actual predecessor
map to every right coordinate. -/
theorem shifted_mem_of_supported_projection
    {w R A κ x B Y V P H Q F T : M.Domain}
    {d : RQNodeData (M:=M) w R A κ} {maps : InternalLabelMaps (M:=M) d}
    (tw : InternalRealTower (M:=M) d maps x)
    (real : Baire_d J w R) (hx : M.mem x R)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (fnV : Fn0_d B Y V)
    (rows : ∀ y f, Rd_entry_d y f V → RejectionRow w d.X d.Q d.p d.G y f)
    (fnH : Fn0_d w P H)
    (support : ∀ (n : NodeIndex (M:=M) w) L, Rd_entry_d n.val L H →
      ∀ a, M.mem a L → ∀ y, M.mem y B → ∀ m, M.mem m w →
        RecordedDrop (M:=M) d.Q d.p V y m n.val a)
    (pair : M.IsCartesianProduct J Q w d.X) (words : Fseq_space_d J w Q F)
    (nodes : ∀ q, M.mem q T → ShiftedWord (M:=M) w d.Q H d.p q)
    (proj : Tp_projection_d J w w Q F T x) : M.mem x A := by
  let K₀ := ZF.modelsKP ZC
  apply Classical.byContradiction
  intro notIn
  obtain ⟨q,qFn,branch,left⟩ := proj
  obtain ⟨b,right⟩ := tp_right_l J ZC pair qFn
  obtain ⟨c,cf,readC⟩ := ZF.exists_compositionFunction ZC J right.1
    (fn0_function_l K₀ d.projection)
  have rightAt {k t i u} (cut : M.IsRestrictionOf J t q k) (hi : M.mem i k)
      (edge : Rd_entry_d i u b) : SupportedRight (M:=M) t i u := by
    obtain ⟨z,y,iz,yu⟩ := (right.2 i u).mp edge
    exact ⟨z,y,(cut.2 i z).mpr ⟨hi,iz⟩,yu⟩
  refine tw.no_thread_through_rejection_support C real hx ((bad x).mpr ⟨hx,notIn⟩)
    fnV rows fnH support ⟨c,fn0_of_function_l K₀ cf,?_,?_⟩
  · intro k j a a' _ hj succ ka ja
    obtain ⟨_,u,ku,ua⟩ := (readC k a).mp ka
    obtain ⟨_,v,jv,va⟩ := (readC j a').mp ja
    obtain ⟨l,succ',hl⟩ := real.1.1.2 j hj
    obtain ⟨t,ht,cut⟩ := (tree_branch_l J ZC real.1 words qFn).mp branch l hl
    have jl := succ'.predecessor_mem
    have kl : M.mem k l := ((real.1.isOrdinal K₀).mem hl).transitive j jl k succ.predecessor_mem
    have vu := (nodes t ht).1 k j u v succ (rightAt cut kl ku) (rightAt cut jl jv)
    have eq := unique_edge d.projection va vu
    exact eq.symm ▸ ua
  · intro k n a L kn ka nl
    obtain ⟨_,u,ku,ua⟩ := (readC k a).mp ka
    have hk := (tw.labelTowerFn.bound_l kn).1
    obtain ⟨j,succ,hj⟩ := real.1.1.2 k hk
    obtain ⟨t,ht,cut⟩ := (tree_branch_l J ZC real.1 words qFn).mp branch j hj
    obtain ⟨s,ks,ns⟩ := (tw.labelTower_spec k n).mp kn
    obtain ⟨_,sFn,sx⟩ := (tw.prefix_spec k s).mp ks
    refine (nodes t ht).2 k n s u a L (rightAt cut succ.predecessor_mem ku)
      ((maps.label_spec s n).mp ns).2 sFn ?_ nl ua
    intro i y iy
    have hi := (sFn.bound_l iy).1
    have ij : M.mem i j := ((real.1.isOrdinal K₀).mem hj).transitive k succ.predecessor_mem i hi
    obtain ⟨d₀,d₁,d₂⟩ := iy
    obtain ⟨v,b',iv,vb⟩ := (left.2 i y).mp ⟨d₀,d₁,sx d₀ d₂⟩
    exact ⟨v,b',(cut.2 i v).mpr ⟨ij,iv⟩,vb⟩
end Sound



section BaseHit
variable {w R A κ x F H P Q : M.Domain}
    {d : RQNodeData (M:=M) w R A κ} {maps : InternalLabelMaps (M:=M) d}
    (real : Baire_d I w R) (hx : M.mem x R) (tw : InternalRealTower (M:=M) d maps x)
    (fnH : Fn0_d w P H)
    (supports : ∀ (n : NodeIndex (M:=M) w) L, Rd_entry_d n.val L H → M.mem L (d.measures n))
    (pair : M.IsCartesianProduct I Q w d.X) (words : Fseq_space_d I w Q F)

include real hx tw fnH supports pair words in
/-- An actual finite tagged section of the shifted tree has measure
one in the same canonical orbit-pushed system. -/
theorem shifted_base_hit {T W : M.Domain}
    (nodes : ∀ q, M.mem q T ↔ M.mem q F ∧ ShiftedWord (M:=M) w d.Q H d.p q)
    (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ n, M.mem n w → ∃ g, IsOrbitSlice_d d.X W n g)
    (step : ∀ k sk gk gsk, M.mem k w → M.mem sk w → M.SuccessorOf sk k →
      IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
      ∀ a v, Rd_entry_d a v gsk ↔ M.mem a d.X ∧ ∃ y r,
        Rd_entry_d a y d.p ∧ Rd_entry_d y r gk ∧ OrbitSnoc_d K k r a v)
    {n s g μ : M.Domain} (nw : M.mem n w) (ns : Rd_entry_d n s tw.prefixGraph)
    (slice : IsOrbitSlice_d d.X W n g) (nμ : Rd_entry_d n μ tw.towerGraph) :
    ∃ R_hit, (∀ a, M.mem a R_hit ↔ M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
      ∃ q, M.mem q T ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧ M.mem R_hit μ := by
  have filters k U (kU : Rd_entry_d k U tw.towerGraph) : FilterZF.Maximal_d (ℳ:=M) d.X U := by
    obtain ⟨t,_,tU⟩ := (tw.tower_spec k U).mp kU
    obtain ⟨l,tl,lU⟩ := (maps.measureMap_spec t U).mp tU
    let i : NodeIndex (M:=M) w := ⟨l,(maps.labelFn.bound_l tl).2⟩
    exact (unique_edge d.measureGraph lU (d.measureRows i)).symm ▸ (d.good i).1
  have lifts k l U V (_hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
      (kU : Rd_entry_d k U tw.towerGraph) (lV : Rd_entry_d l V tw.towerGraph) : Projects U V d.p :=
    tw.tower_projects Z real hx hl (fun j => (succ j).trans
      (or_congr_right ⟨Z.1.eq_of_same_members j k,fun e => e ▸ fun _ => Iff.rfl⟩)) kU lV
  have large k l S U (kl : Rd_entry_d k l tw.labelTower) (lS : Rd_entry_d l S H)
      (kU : Rd_entry_d k U tw.towerGraph) : M.mem S U := by
    obtain ⟨t,kt,tl⟩ := (tw.labelTower_spec k l).mp kl
    obtain ⟨t',kt',t'U⟩ := (tw.tower_spec k U).mp kU
    have eq := unique_edge tw.prefixFn kt' kt
    have row := maps.measure_eq_chosen ⟨l,(maps.labelFn.bound_l tl).2⟩ tl (eq ▸ t'U)
    exact row.symm ▸ supports _ S lS
  obtain ⟨B,bμ,bX,good⟩ := shifted_orbit_hits_large Z real.1 seq slices step
    tw.labelTowerFn fnH tw.towerFn d.projection filters lifts large n nw μ nμ
  have link := shifted_orbit_links Z real.1 seq slices step n nw
  obtain ⟨_,sf,sx⟩ := (tw.prefix_spec n s).mp ns
  obtain ⟨R_hit,read⟩ := base_tag_preimage_exists Z (n:=n) (Q:=Q) (Y:=d.X) (D:=T) (s:=s) (g:=g)
  refine ⟨R_hit,read,(filters n μ nμ).1.2.2.1 B R_hit bμ ?_ (fun a h => ((read a).mp h).1)⟩
  intro a ab
  refine (read a).mpr ⟨bX a ab,?_⟩
  intro v av
  have vf := slice_value Z seq slices nw slice.1 av
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair sf vf
  have right {k b} (h : SupportedRight (M:=M) q k b) : Rd_entry_d k b v := by
    obtain ⟨p,x,kp,px⟩ := h
    obtain ⟨x',b',_,kb',pp⟩ := (zip k p).mp kp
    exact (I.injective pp px).2 ▸ kb'
  refine ⟨q,(nodes q).mpr ⟨(words q).mpr ⟨n,nw,fn0_function_l K qf⟩,?_⟩,qf,zip⟩
  refine ⟨fun k j b c succ kb jc => link g a v k j b c slice.1 av succ (right kb) (right jc),?_⟩
  intro k l t u b S ku lt tf onPrefix lS ub
  have kv := right ku
  have kn := (vf.bound_l kv).1
  have kw := (real.1.isOrdinal K).transitive n nw k kn
  have ts : M.MemberSubset t s := by
    intro z hz
    obtain ⟨i,_,y,_,p⟩ := tf.1 z hz
    obtain ⟨v',r,iv,pr⟩ := onPrefix i y ⟨z,p,hz⟩
    obtain ⟨y',u',iy',_,p'⟩ := (zip i v').mp iv
    obtain rfl := (I.injective p' pr).1
    obtain ⟨z',zp,zt⟩ := iy'
    exact I.unique zp p ▸ zt
  have kt : Rd_entry_d k t tw.prefixGraph := (tw.prefix_spec k t).mpr
    ⟨kw,tf,fun z hz => sx z (ts z hz)⟩
  have tl : Rd_entry_d t l maps.L := (maps.label_spec t l).mpr
    ⟨(maps.mem_Pref t).mpr ⟨k,kw,tf⟩,lt⟩
  have kl := (tw.labelTower_spec k l).mpr ⟨t,kt,tl⟩
  exact good a ab g v k u b l S slice.1 av kv ub kl lS

end BaseHit



section Presentation
variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZC)

include C in
set_option maxHeartbeats 3100000 in
/-- From the literal native representation at one adequate degree,
construct one actual tree and one internally countable complete pool.
Its weak homogeneity and exact real projection are both conclusions. -/
theorem steel_measured_positive_of_representation
    {w R A κ Cart f : M.Domain} (real : Baire_d J w R)
    (d : RQNodeData (M:=M) w R A κ) (oκ : M.IsOrdinal κ) (wκ : M.mem w κ)
    (index : M.IsCartesianProduct J Cart R w) (bound : M.IsSetInjectionFromTo J f Cart κ) :
    ∃ Q F T U,
      M.IsCartesianProduct J Q w d.X ∧ Fseq_space_d J w Q F ∧ Tree_d F T ∧
      M.CardinalLessOrEqual J U w ∧ RQOrbitPoolData (M:=M) (ω:=w) (P:=d.X) (U_t:=U) d ∧
      (∀ x, Fn0_d w w x → (M.mem x A ↔ Td_measured_projection_d w d.X Q T U x)) ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d J w w Q F T x ↔ M.mem x A)) := by
  let K₀ := ZF.modelsKP ZC
  obtain ⟨B,Y,V,bad,fnV,rows⟩ := exists_rejection_table C d
  obtain ⟨J',prod⟩ := ZF.exists_cartesianProduct ZC J B w
  have sub : M.MemberSubset J' Cart := fun z hz => by
    obtain ⟨a,ha,n,hn,p⟩ := (prod z).mp hz
    exact (index z).mpr ⟨a,((bad a).mp ha).1,n,hn,p⟩
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection ZC J sub
  obtain ⟨_,inj⟩ := ZF.exists_compositionInjection ZC J ji bound
  have degree (n : NodeIndex (M:=M) w) : CompleteOn J' (d.measures n) :=
    CompleteOn.of_index_injection ZC (d.good n).1.1.2.1 (d.good n).2 inj
  obtain ⟨P,H,_,fnH,support⟩ := rejection_support_table C d fnV rows prod degree
  have large (n : NodeIndex (M:=M) w) L (nl : Rd_entry_d n.val L H) : M.mem L (d.measures n) :=
    (support n L nl).1
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct ZC J w d.X
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l J ZC real.1 Q
  obtain ⟨T,tree,nodes⟩ := exists_shifted_supported_tree ZC w d.Q H d.p F
  have sound (x : M.Domain) (fx : Fn0_d w w x) (proj : Tp_projection_d J w w Q F T x) : M.mem x A := by
    have xr := (real.2 x).mpr (fn0_function_l K₀ fx)
    obtain ⟨m,tw,_,_⟩ := d.exists_realTower_of_mem ZC real xr
    exact shifted_mem_of_supported_projection C tw real xr bad fnV rows fnH
      (fun n L nl a ha => (((support n L nl).2 a).mp ha).2) pair words
      (fun q hq => ((nodes q).mp hq).2) proj
  obtain ⟨S,W,space,seq,slices,_,step⟩ := internal_orbit_family_exists ZC real.1 d.projection
  have step' k sk gk gsk (hk : M.mem k w) (hsk : M.mem sk w) (succ : M.SuccessorOf sk k)
      (h₀ : IsOrbitSlice_d d.X W k gk) (h₁ : IsOrbitSlice_d d.X W sk gsk) :=
    step k sk gk gsk hk hsk succ h₀.1 h₁.1
  obtain ⟨r,ident⟩ := ZF.exists_identityBijection ZC J w
  have hr : M.mem r R := (real.2 r).mpr ident.1.1
  obtain ⟨m⟩ := d.buildInternalLabelMaps ZC
  obtain ⟨initial⟩ := m.buildRealTower ZC real d hr
  obtain ⟨Idx,U,π,_,_,_,idx,_,_,fnπ,rows₀,onto₀,_,_,_,_,_,_,pool⟩ :=
    initial.buildTdTower_from_orbit ZC real.1 real d m hr space seq slices step
  have idxSmall := ZF.countable_product_l J ZC real.1
    (show M.CardinalLessOrEqual J w w from ⟨r,ident.1⟩) ⟨r,ident.1⟩ idx
  have small := pool_small_of_surjection ZC C idxSmall fnπ onto₀
  have positive (x : M.Domain) (fx : Fn0_d w w x) (ha : M.mem x A) :
      Td_measured_projection_d w d.X Q T U x := by
    have hx := (real.2 x).mpr (fn0_function_l K₀ fx)
    obtain ⟨tw⟩ := m.buildRealTower ZC real d hx
    obtain ⟨J₁,V,ρ,_,N,_,prod₁,_,_,fnρ,rows₁,onto₁,_,_,fnN,reads,_,coh,_⟩ :=
      tw.buildTdTower_from_orbit ZC real.1 real d m hx space seq slices step
    have eqJ := ZC.1.eq_of_same_members J₁ Idx fun a => (prod₁ a).trans (idx a).symm
    have sameIndex : Fn0_d (M:=M) J₁ V ρ := fnρ
    rw [eqJ] at sameIndex rows₁ onto₁
    have same := orbit_pool_eq ZC seq d.measureGraph fnπ sameIndex rows₀ rows₁ onto₀ onto₁
    subst V
    have tower := tw.measureTower_of_pushforward_rows ZC oκ wκ fnN coh reads
    obtain ⟨θ,hartogs⟩ := ZF.exists_hartogsNumber ZC J S
    have complete := rq_thread_complete_of_mem_A_pullback ZC C real.1 space hartogs.1
      (hartogs.not_cardinalLessOrEqual K₀) tower tw seq slices step' reads hx ha
    have sections := (tw.sections_iff_buildTdTower_base_preimage ZC
      (Q:=Q) (D:=T) seq fnN reads).mpr (fun n s g _ μ nw ns sg _ nμ =>
        shifted_base_hit ZC real hx tw fnH large pair words nodes seq slices step' nw ns sg nμ)
    exact ⟨N,fnN,sections,coh,complete⟩
  have branch x (fx : Fn0_d w w x) (h : Td_measured_projection_d w d.X Q T U x) :=
    h.branch_l ZC C real.1 pair words fx
  exact ⟨Q,F,T,U,pair,words,tree,small,pool,fun x fx => ⟨positive x fx,fun h => sound x fx (branch x fx h)⟩,
    fun x fx => ⟨sound x fx,fun h => branch x fx (positive x fx h)⟩⟩

end Presentation
#print axioms shifted_base_hit
#print axioms steel_measured_positive_of_representation



section Bounded
variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZC)

include C in
private theorem steel_max_below {L a b : M.Domain} (oL : M.IsOrdinal L)
    (aL : M.mem a L) (bL : M.mem b L) :
    ∃ c, M.mem c L ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZC) (oL.mem aL) (oL.mem bL) with rfl | lt | gt
  · exact ⟨a,aL,fun _ h => h,fun _ h => h⟩
  · exact ⟨b,bL,(oL.mem bL).transitive.memberSubset lt,fun _ h => h⟩
  · exact ⟨a,aL,fun _ h => h,(oL.mem aL).transitive.memberSubset gt⟩

include C in
set_option maxHeartbeats 2200000 in
/-- Complete cofinal native representations provide actual signed
ground trees and an absolute complement for the indicated small
forcing. The witness degree is chosen strictly below the strong limit;
no unbounded completeness or supplied base-hit law is used. -/
theorem steel_measured_bounded_complement
    {w L η R A B U : M.Domain} (real : Baire_d J w R)
    (cofinal : SteelMeasuredBelow (M:=M) w R L A)
    (sl : M.IsStrongLimitCardinal J L) (lim : M.IsLimitOrdinal L)
    (wL : M.mem w L) (eL : M.mem η L) (inf : M.IsInfiniteCardinal J w η)
    (rsmall : M.CardinalLessOrEqual J R η) (bsmall : M.CardinalLessOrEqual J B η)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (O : Cond_order_d M B U B) :
    ∃ H Q F T S, M.IsOrdinal H ∧ GroundPair ZC w R A H Q F T S ∧
      QComplements (M:=M) B U w Q F T S := by
  obtain ⟨PW,powW⟩ := ZF.exists_powerSet ZC w
  obtain ⟨WP,names⟩ := ZF.exists_cartesianProduct ZC J w B
  obtain ⟨PN,powN⟩ := ZF.exists_powerSet ZC WP
  obtain ⟨Cart,prod⟩ := ZF.exists_cartesianProduct ZC J R w
  have wpSmall := ZF.infinite_product_l J ZC real.1 inf inf.2 bsmall names
  have cartSmall := ZF.infinite_product_l J ZC real.1 inf rsmall inf.2 prod
  obtain ⟨a,aL,pw⟩ := ZF.strong_power_bound_l J ZC sl eL inf.2 powW
  obtain ⟨b,bL,pn⟩ := ZF.strong_power_bound_l J ZC sl eL wpSmall powN
  obtain ⟨μ,mL,am,bm⟩ := steel_max_below C lim.1 aL bL
  obtain ⟨ν,vL,mv,ev⟩ := steel_max_below C lim.1 mL eL
  obtain ⟨c,cL,vc,wc⟩ := steel_max_below C lim.1 vL wL
  obtain ⟨κ,kL,ck⟩ := lim.2.2 c cL
  have oκ := lim.1.mem kL
  have wκ : M.mem w κ := by
    have ow := real.1.isOrdinal (ZF.modelsKP ZC)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZC) ow (lim.1.mem cL) with eq | lt | gt
    · exact eq.symm ▸ ck
    · exact oκ.transitive c ck w lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZC) c (wc c gt)).elim
  have mk : M.mem μ κ := by
    have sub : M.MemberSubset μ c := fun t ht => vc _ (mv _ ht)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZC) (lim.1.mem mL) (lim.1.mem cL) with eq | lt | gt
    · exact eq.symm ▸ ck
    · exact oκ.transitive c ck μ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZC) c (sub c gt)).elim
  obtain ⟨j,jf⟩ := ZF.exists_inclusionInjection ZC J am
  obtain ⟨k,kf⟩ := ZF.exists_inclusionInjection ZC J bm
  obtain ⟨f,ff⟩ := pw
  obtain ⟨g,gf⟩ := pn
  have pwμ := ZF.exists_compositionInjection ZC J ff jf
  have pnμ := ZF.exists_compositionInjection ZC J gf kf
  obtain ⟨h,hf⟩ := ZF.exists_inclusionInjection ZC J
    (show M.MemberSubset η κ from fun x hx => oκ.transitive.memberSubset ck _ (vc _ (ev _ hx)))
  obtain ⟨f₀,ff₀⟩ := cartSmall
  obtain ⟨s,si⟩ := ZF.exists_compositionInjection ZC J ff₀ hf
  let d := (show Represents (M:=M) w R A κ from cofinal.2 κ kL).toRQNodeData
  obtain ⟨Q,F,T,U_t,pair,words,tree,small,pool,measured,projected⟩ :=
    steel_measured_positive_of_representation C real d oκ wκ prod si
  obtain ⟨gc⟩ := rq_ground_complement_of_pool C real d oκ wκ small powW pwμ mk
    pool measured projected
  exact rq_ground_pair_forcing C count O real oκ wκ mk names powN pnμ small
    (pool.toCompletePool ZC d oκ) gc pair words tree measured

end Bounded
#print axioms steel_measured_bounded_complement

end UltimateL.Sealing.Measure
