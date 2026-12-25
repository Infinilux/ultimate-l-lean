import UltimateL_WoodinIssue30BadRows

/-!
# Issue 30: the finite clash test uses literal node restrictions

Equal positions supply total maps U,V of ω. Their finite graph cuts
are checked only where both coordinates are visible; one does not
assume that initial n labels on each side are paired below n.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_cut_width {w n s f : M.Domain} (sub : M.MemberSubset n w)
    (dom : Structure.IsDomainOf I w f) (cut : Structure.IsRestrictionOf I s f n) :
    Issue30Width (M:=M) n s := by
  intro i
  constructor
  · intro hi
    obtain ⟨x,hx⟩ := (dom i).mp (sub i hi)
    exact ⟨x,(cut.2 _ _).mpr ⟨hi,hx⟩⟩
  · rintro ⟨b,hb⟩
    exact ((cut.2 i b).mp hb).1

theorem issue30_cuts_extend {n m f s t : M.Domain} (sub : M.MemberSubset n m)
    (sn : Structure.IsRestrictionOf I s f n) (tm : Structure.IsRestrictionOf I t f m) :
    M.MemberSubset s t := by
  intro p ps
  obtain ⟨i,b,code,row⟩ := sn.1.mem_iff_pairMember.mp ps
  obtain ⟨hi,rf⟩ := (sn.2 i b).mp row
  exact tm.1.mem_iff_pairMember.mpr ⟨i,b,code,(tm.2 i b).mpr ⟨sub i hi,rf⟩⟩

theorem issue30_nodes_extend {n m h A R F r t s : M.Domain} (sub : M.MemberSubset n m)
    (ff : Structure.IsSetFunction I F)
    (old : Issue30Node Z h A R F r n t) (new : Issue30Node Z h A R F r m s) :
    Issue30Extends (M:=M) n t s := by
  obtain ⟨a,b,c,x,y,J,W,V,h₁,h₂,h₃,h₄,fx,fy,j,_,wr,_,_,vs⟩ := old
  obtain ⟨a',b',c',x',y',J',W',V',g₁,g₂,g₃,g₄,fx',fy',j',_,wr',_,_,vs'⟩ := new
  have same i (hi : M.mem i n) : M.mem i J ↔ M.mem i J' :=
    (j i).trans ((and_congr (iff_of_true hi (sub i hi)) Iff.rfl).trans (j' i).symm)
  refine ⟨x,y,J,W,V,x',y',J',W',V',⟨a,b,c,h₁,h₂,h₃,h₄⟩,⟨a',b',c',g₁,g₂,g₃,g₄⟩,
    issue30_cuts_extend Z sub fx fx',issue30_cuts_extend Z sub fy fy',same,?_,?_⟩
  · intro i hi k hk
    exact (wr i k).trans ((and_congr (same i hi) (and_congr (same k hk) Iff.rfl)).trans
      (wr' i k).symm)
  · intro i _ z w zz ww
    obtain ⟨u,iu,zu⟩ := vs i z zz
    obtain ⟨v,iv,wv⟩ := vs' i w ww
    obtain rfl := ff.2 _ _ _ iu iv
    exact issue30_cuts_extend Z sub zu wv

theorem issue30_cut_label {w n h A R F r t a d z i : M.Domain} (sub : M.MemberSubset n w)
    (frame : Issue30Frame Z w A R F) (dh : Structure.IsDomainOf I w h)
    (dr : Structure.IsDomainOf I w r)
    (node : Issue30Node Z h A R F r n t) (an : M.mem a n) (dn : M.mem d n)
    (label : Entry_d M a z F) (digit : Entry_d M d i z) :
    ∃ x y J W V c, Issue30Pack (M:=M) t x y J W V ∧ Structure.IsRestrictionOf I x h n ∧
      Issue30Width (M:=M) n x ∧ Issue30Width (M:=M) n y ∧ M.mem a J ∧
      Entry_d M a c V ∧ Entry_d M d i c ∧
      (∀ j, M.mem j n → ∀ k, M.mem k n → (Entry_d M j k W ↔ Entry_d M j k R)) := by
  obtain ⟨b,p,q,x,y,J,W,V,h₁,h₂,h₃,h₄,fx,fy,j,_,wr,_,dv,vs⟩ := node
  obtain ⟨_,_,typed,_,_,_,ff,df,_⟩ := frame
  have aj := (j a).mpr ⟨an,(df a).mpr ⟨z,label⟩⟩
  obtain ⟨c,cv⟩ := (dv a).mp aj
  obtain ⟨u,au,cut⟩ := vs a c cv
  obtain rfl := ff.2 a z u label au
  refine ⟨x,y,J,W,V,c,⟨b,p,q,h₁,h₂,h₃,h₄⟩,fx,issue30_cut_width Z sub dh fx,
    issue30_cut_width Z sub dr fy,aj,cv,(cut.2 _ _).mpr ⟨dn,digit⟩,?_⟩
  intro l ln k kn
  apply (wr l k).trans
  exact ⟨fun v => v.2.2,fun v => ⟨(j l).mpr ⟨ln,(typed l k v).1⟩,
    (j k).mpr ⟨kn,(typed l k v).2⟩,v⟩⟩


theorem issue30_align_cut {w n a b R T W Y U V u v : M.Domain}
    (sub : M.MemberSubset n w) (an : M.mem a n) (bn : M.mem b n)
    (left : ∀ i, M.mem i n → ∀ j, M.mem j n → (Entry_d M i j W ↔ Entry_d M i j R))
    (right : ∀ i, M.mem i n → ∀ j, M.mem j n → (Entry_d M i j Y ↔ Entry_d M i j T))
    (cu : Structure.IsRestrictionOf I u U n) (cv : Structure.IsRestrictionOf I v V n)
    (ok : Issue30Align (M:=M) w a b R T U V) : Issue30Align (M:=M) n a b W Y u v := by
  have un i (hi : M.mem i n) j : Entry_d M i j u ↔ Entry_d M i j U :=
    (cu.2 i j).trans ⟨And.right,fun h => ⟨hi,h⟩⟩
  have vn j (hj : M.mem j n) i : Entry_d M j i v ↔ Entry_d M j i V :=
    (cv.2 j i).trans ⟨And.right,fun h => ⟨hj,h⟩⟩
  constructor
  · intro i hi j hj
    exact (and_congr (left i hi a an) (un i hi j)).trans
      ((ok.1 i (sub i hi) j (sub j hj)).trans
        (and_congr (right j hj b bn) (vn j hj i)).symm)
  · intro i hi j hj l hl r hr ia ij la lr
    exact (left i hi l hl).trans ((ok.2 i (sub i hi) j (sub j hj) l (sub l hl) r (sub r hr)
      ((left i hi a an).mp ia) ((un i hi j).mp ij)
      ((left l hl a an).mp la) ((un l hl r).mp lr)).trans (right j hj r hr).symm)

set_option maxHeartbeats 800000 in
theorem issue30_clash_at_cut {w n h A B R T F D r q t s a b d z y i j U V u v : M.Domain}
    (sub : M.MemberSubset n w) (an : M.mem a n) (bn : M.mem b n) (dn : M.mem d n)
    (left : Issue30Frame Z w A R F) (right : Issue30Frame Z w B T D)
    (dh : Structure.IsDomainOf I w h) (dr : Structure.IsDomainOf I w r)
    (dq : Structure.IsDomainOf I w q) (du : Structure.IsDomainOf I w U)
    (dv : Structure.IsDomainOf I w V)
    (lt : Issue30Node Z h A R F r n t) (rs : Issue30Node Z h B T D q n s)
    (lz : Entry_d M a z F) (ry : Entry_d M b y D)
    (di : Entry_d M d i z) (dj : Entry_d M d j y) (ne : i ≠ j)
    (cu : Structure.IsRestrictionOf I u U n) (cv : Structure.IsRestrictionOf I v V n)
    (ok : Issue30Align (M:=M) w a b R T U V) : Issue30Clash (M:=M) a b d n t s u v := by
  obtain ⟨x,r',A',W,F',z',pt,cx,wx,wr,aa,az,hi,l⟩ := issue30_cut_label Z sub left dh dr lt an dn lz di
  obtain ⟨x',q',B',Y,D',y',ps,cx',_,wq,bb,by',hj,r⟩ := issue30_cut_label Z sub right dh dq rs bn dn ry dj
  obtain rfl := cx.eq Z.1 cx'
  exact ⟨an,bn,dn,issue30_cut_width Z sub du cu,issue30_cut_width Z sub dv cv,
    x,r',A',W,F',q',B',Y,D',z',y',i,j,pt,ps,wx,wr,wq,aa,bb,az,by',hi,hj,ne,
    issue30_align_cut Z sub an bn l r cu cv ok⟩

#print axioms issue30_nodes_extend
#print axioms issue30_cut_label
#print axioms issue30_clash_at_cut
end UltimateL.Intro.WeakCollapse
