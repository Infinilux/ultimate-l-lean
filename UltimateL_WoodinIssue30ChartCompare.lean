import UltimateL_WoodinIssue30MarkedChart

/-!
# Issue 30: pin a label by initial comparison, not by a chosen code

Neither the embedding nor the tree axioms use a preferred numbering
of the chart. The first disagreement is chosen in the object model,
so the proof also covers externally ill-founded codes.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_option maxHeartbeats 1500000 in
theorem issue30_initial_label {w A R F B T D J ξ m n z y : M.Domain}
    (frame : Issue30Frame Z w B T D)
    (emb : Issue30Initial Z A R F B T D J)
    (left : Issue30Index Z A R ξ m) (right : Issue30Index Z B T ξ n)
    (lz : Entry_d M m z F) (ry : Entry_d M n y D) : z = y := by
  obtain ⟨ox,δ,f,su,fn,tm,lp⟩ := left
  obtain ⟨_,δ',g,su',gn,tn,rp⟩ := right
  obtain rfl := su.eq Z.1 su'
  obtain ⟨_,_,_,ir,tri,_,df,_⟩ := frame
  obtain ⟨jj,move⟩ := emb
  have down {i k} (id : M.mem i δ) (ki : M.mem k i) : M.mem k δ := by
    apply (su k).mpr
    left
    rcases (su i).mp id with ix | eq
    · exact ox.transitive _ ix _ ki
    · exact Z.1.eq_of_same_members _ _ eq ▸ ki
  obtainₛ U, bad := ⟪i ∈ δ | ¬ ∃ a b,
      entry_sat_l(i,a,f) ∧ entry_sat_l(i,b,g) ∧ entry_sat_l(a,b,J)⟫
  have none (i : M.Domain) (hu : M.mem i U) : False := by
    obtain ⟨l,lu,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨i,hu⟩
    obtain ⟨ld,fail⟩ := (bad l).mp lu
    obtain ⟨a,aa,fa⟩ := fn.2.2 l ld
    obtain ⟨b,bb,gb⟩ := gn.2.2 l ld
    obtain ⟨c,cb,jc⟩ := jj.2.2 a aa
    have earlier {k} (kl : M.mem k l) :
        ∃ u v, Entry_d M k u f ∧ Entry_d M k v g ∧ Entry_d M u v J := by
      apply Classical.byContradiction
      exact fun err => least k ((bad k).mpr ⟨down ld kl,err⟩) kl
    have same t (tb : M.mem t B) : Entry_d M t c T ↔ Entry_d M t b T := by
      apply (move a aa c cb jc).2 t tb |>.trans
      apply Iff.trans _ (rp l ld b bb gb t tb).symm
      constructor
      · rintro ⟨u,ua,lt,ju⟩
        obtain ⟨k,kl,fk⟩ := (lp l ld a aa fa u ua).mp lt
        obtain ⟨u',v',fu,gv,jv⟩ := earlier kl
        obtain rfl := fn.1.2 k u u' fk fu
        obtain rfl := jj.1.2 u t v' ju jv
        exact ⟨k,kl,gv⟩
      · rintro ⟨k,kl,gk⟩
        obtain ⟨u,v,fu,gv,jv⟩ := earlier kl
        obtain rfl := gn.1.2 k t v gk gv
        have ua := fn.output_mem_of_pairMember fu
        exact ⟨u,ua,(lp l ld a aa fa u ua).mpr ⟨k,kl,fu⟩,jv⟩
    have eq : c = b := by
      rcases tri c cb b bb with eq | lt | gt
      · exact eq
      · exact (ir c cb ((same c cb).mpr lt)).elim
      · exact (ir b bb ((same b bb).mp gt)).elim
    exact fail ⟨a,b,fa,gb,eq ▸ jc⟩
  have last : ∃ a b, Entry_d M ξ a f ∧ Entry_d M ξ b g ∧ Entry_d M a b J := by
    apply Classical.byContradiction
    exact fun fail => none ξ ((bad ξ).mpr ⟨su.predecessor_mem,fail⟩)
  obtain ⟨a,b,fa,gb,jb⟩ := last
  obtain rfl := fn.1.2 ξ m a tm fa
  obtain rfl := gn.1.2 ξ n b tn gb
  exact df.2 n z y ((move m (fn.output_mem_of_pairMember tm) n
    (gn.output_mem_of_pairMember tn) jb).1 z lz) ry

set_predicate Issue30Comparable / issue30Comparable_m (S w h) in M using Z :=
  ⟪∀ A R F B T D, Issue30Chart(S,w,h,A,R,F) → Issue30Chart(S,w,h,B,T,D) →
      (∃ J, Issue30Initial(A,R,F,B,T,D,J)) ∨ (∃ J, Issue30Initial(B,T,D,A,R,F,J))⟫

theorem issue30_label_coherent {w L S H h : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k)
    (comp : Issue30Comparable Z S w h) (ξ z y : M.Domain)
    (left : Issue30Label issue30MarkSchema S H ξ z)
    (right : Issue30Label issue30MarkSchema S H ξ y) : z = y := by
  obtain ⟨A,R,F,m,ca,ix,lz⟩ := (issue30_mark_denote Z hw space path only _ _ _).mp left
  obtain ⟨B,T,D,n,cb,iy,ry⟩ := (issue30_mark_denote Z hw space path only _ _ _).mp right
  rcases comp A R F B T D ca cb with ⟨J,emb⟩ | ⟨J,emb⟩
  · exact issue30_initial_label Z cb.1 emb ix iy lz ry
  · exact (issue30_initial_label Z ca.1 emb iy ix ry lz).symm


/- Single marked chart hit. There is no requirement that its position
be least or its label be preferred. There is no enumeration of old
reals in this hypothesis, and no query to addresses of new reals. -/
variable (τ : UnarySchema 3)
set_predicate Issue30ChartHit / issue30ChartHit_m (w L S h R D) in M using Z :=
  ⟪∃ A T F m ξ z, Issue30Chart(S,w,h,A,T,F) ∧ Issue30Index(A,T,ξ,m) ∧ entry_sat_l(m,z,F) ∧
    ∀ e ∈ w, ∀ y ∈ R, Issue30Output[τ] (w,L,h,e,y) → (Issue30Bit(e,z) ↔ y ∈ D)⟫

theorem issue30_position_from_chart {w L S H h R D : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k) (sub : M.MemberSubset D R)
    (total : ∀ y, M.mem y R → ∃ e, M.mem e w ∧ Issue30Addr (issue30AddressSchema τ) H e y)
    (comp : Issue30Comparable Z S w h) (hit : Issue30ChartHit Z τ w L S h R D) :
    ∃ ξ, M.IsOrdinal ξ ∧
      Issue30Position issue30MarkSchema (issue30AddressSchema τ) S H R ξ D := by
  obtain ⟨A,T,F,m,ξ,z,chart,index,label,bits⟩ := hit
  refine ⟨ξ,index.1,(issue30Position_iff_mark _ _ Z.1 hw sub total
    (issue30_label_coherent Z hw space path only comp ξ)).mpr ⟨z,?_,?_⟩⟩
  · exact (issue30_mark_denote Z hw space path only _ _ _).mpr ⟨A,T,F,m,chart,index,label⟩
  · intro e ew y yr read
    exact bits e ew y yr ((issue30_address_denote Z τ hw space path only _ _).mp read)

#print axioms issue30_initial_label
#print axioms issue30_label_coherent
#print axioms issue30_position_from_chart
end UltimateL.Intro.WeakCollapse
