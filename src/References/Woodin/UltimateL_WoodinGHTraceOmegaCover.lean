import UltimateL_WoodinGHTraceOmega

/-! Pulling back countably many small parameters. One may choose auxiliary
parameters upstairs and bring the resulting small table back. In particular
the class of preserved alphabets is closed under finite unions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

include W C in
theorem gh_omega_closed_select {F : M.Domain} {T : N.Domain}
    (closed : GhOmegaClosed e w X) (ff : Fn0_d (e.map w) (e.map B) F)
    (total : ∀ b, N.mem b B → ∃ x, N.mem x X ∧ Rd_entry_d b x T) :
    ∃ f, Fn0_d w X f ∧ ∀ i a b, Rd_entry_d i a f → Rd_entry_d (e.map i) (e.map b) F →
      Rd_entry_d b a T := by
  let X' := e.map X
  let w' := e.map w
  let T' := e.map T
  have im := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  obtainₛ Q,prod := ⟪w' × X'⟫ using J
  obtainₛ S,law := ⟪p ∈ Q | ∃ i x y, kpair0_sat_l(p,i,x) ∧
    rd_entry0_sat_l(i,y,F) ∧ rd_entry0_sat_l(y,x,T')⟫
  have all i (iw : M.mem i w') : ∃ a, M.mem a X' ∧ Rd_entry_d i a S := by
    obtain ⟨v,vb,iv⟩ := ff.2.1 i iw
    obtain ⟨b,bb,rfl⟩ := (e.full B v).mp vb
    obtain ⟨a,ax,ba⟩ := total b bb
    obtain ⟨p,pr⟩ := J.total i (e.map a)
    have ax' := e.mem.mpr ax
    exact ⟨_,ax',p,pr,(law p).mpr ⟨(prod p).mpr ⟨i,iw,_,ax',pr⟩,
      i,_,_,pr,iv,(im b a T).mp ba⟩⟩
  obtain ⟨G,fg,pass⟩ := ZFC.uniformize_l J C all
  obtain ⟨g,gf,read⟩ := closed G (fn0_of_function_l K fg)
  refine ⟨g,gf,?_⟩
  intro i a b ia ib
  obtain ⟨p,pr,ps⟩ := pass _ _ (read i a ia)
  obtain ⟨_,_,_,v,pr',iv,va⟩ := (law p).mp ps
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  exact (im b a T).mpr ((fn0_function_l K ff).1.2 _ _ _ iv ib ▸ va)

include W C in
theorem gh_omega_closed_pad {F : M.Domain} (closed : GhOmegaClosed e w X)
    (ne : ∃ d, N.mem d X) (ff : Fn0_d (e.map w) (e.map B) F) :
    ∃ f, Fn0_d w X f ∧ ∀ i a b, Rd_entry_d i a f → Rd_entry_d (e.map i) (e.map b) F →
      N.mem b X → a = b := by
  obtainₛ U,un := ⟪B ∪ X⟫
  obtainₛ T,_rel,law := ⟪b,x ∈ U | b ∈ X → x = b⟫ using I
  have all b (bb : N.mem b B) : ∃ x, N.mem x X ∧ Rd_entry_d b x T := by
    by_cases bx : N.mem b X
    · have bu := (un b).mpr (.inl bb)
      exact ⟨b,bx,(law b b).mpr ⟨bu,bu,fun _ => rfl⟩⟩
    · obtain ⟨d,dx⟩ := ne
      exact ⟨d,dx,(law b d).mpr ⟨(un b).mpr (.inl bb),(un d).mpr (.inr dx),fun h => (bx h).elim⟩⟩
  obtain ⟨f,fn,read⟩ := gh_omega_closed_select W C e closed ff all
  exact ⟨f,fn,fun i a b ia ib => ((law b a).mp (read i a b ia ib)).2.2⟩

include W C in
set_option maxHeartbeats 1300000 in
theorem gh_omega_closed_union (hw : N.IsOmega w) (nat : GhOmegaClosed e w w)
    (cx : GhOmegaClosed e w X) (cy : GhOmegaClosed e w Y)
    (nx : ∃ a, N.mem a X) (ny : ∃ b, N.mem b Y)
    (sub : ∀ b, N.mem b B → N.mem b X ∨ N.mem b Y) : GhOmegaClosed e w B := by
  intro F ff
  obtain ⟨g,gf,gx⟩ := gh_omega_closed_pad W C e cx nx ff
  obtain ⟨h,hf,hy⟩ := gh_omega_closed_pad W C e cy ny ff
  obtain ⟨o,zero,ow⟩ := hw.1.1
  obtain ⟨l,succ,lw⟩ := hw.1.2 o ow
  have diff : l ≠ o := fun eq => zero o (eq ▸ succ.predecessor_mem)
  obtainₛ U,un := ⟪B ∪ w⟫
  obtainₛ T,_rel,law := ⟪b,x ∈ U | b ∈ X ↔ x = o⟫ using I
  have all b (bb : N.mem b B) : ∃ x, N.mem x w ∧ Rd_entry_d b x T := by
    have bu := (un b).mpr (.inl bb)
    by_cases bx : N.mem b X
    · exact ⟨o,ow,(law b o).mpr ⟨bu,(un o).mpr (.inr ow),iff_of_true bx rfl⟩⟩
    · exact ⟨l,lw,(law b l).mpr ⟨bu,(un l).mpr (.inr lw),iff_of_false bx diff⟩⟩
  obtain ⟨f,fn,read⟩ := gh_omega_closed_select W C e nat ff all
  have flag i (iw : N.mem i w) b (ib : Rd_entry_d (e.map i) (e.map b) F) :
      N.mem b X ↔ Rd_entry_d i o f := by
    obtain ⟨v,_,iv⟩ := fn.2.1 i iw
    exact (((law b v).mp (read i v b iv ib)).2.2).trans
      ⟨fun eq => eq ▸ iv,fun io => (fn0_function_l k fn).1.2 i v o iv io⟩
  have actual i (iw : N.mem i w) :
      ∃ b, N.mem b B ∧ Rd_entry_d (e.map i) (e.map b) F ∧
        (Rd_entry_d i o f ∧ Rd_entry_d i b g ∨ ¬ Rd_entry_d i o f ∧ Rd_entry_d i b h) := by
    obtain ⟨v,vb,iv⟩ := ff.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨b,bb,rfl⟩ := (e.full B v).mp vb
    refine ⟨b,bb,iv,?_⟩
    by_cases bx : N.mem b X
    · obtain ⟨a,_,ia⟩ := gf.2.1 i iw
      exact .inl ⟨(flag i iw b iv).mp bx,gx i a b ia iv bx ▸ ia⟩
    · obtain ⟨a,_,ia⟩ := hf.2.1 i iw
      exact .inr ⟨mt (flag i iw b iv).mpr bx,hy i a b ia iv ((sub b bb).resolve_left bx) ▸ ia⟩
  have uniq i a b (ha : Rd_entry_d i o f ∧ Rd_entry_d i a g ∨ ¬ Rd_entry_d i o f ∧ Rd_entry_d i a h)
      (hb : Rd_entry_d i o f ∧ Rd_entry_d i b g ∨ ¬ Rd_entry_d i o f ∧ Rd_entry_d i b h) : a = b := by
    rcases ha with ⟨io,ia⟩|⟨io,ia⟩ <;> rcases hb with ⟨io',ib⟩|⟨io',ib⟩
    · exact (fn0_function_l k gf).1.2 i a b ia ib
    · exact (io' io).elim
    · exact (io io').elim
    · exact (fn0_function_l k hf).1.2 i a b ia ib
  obtainₛ (point) L,lf,lr := ⟪i ∈ w ↦ b ∈ B |
    (rd_entry0_sat_l(i,o,f) ∧ rd_entry0_sat_l(i,b,g)) ∨
    (¬ rd_entry0_sat_l(i,o,f) ∧ rd_entry0_sat_l(i,b,h))⟫ using I
  case bound =>
    intro i a iw hit
    obtain ⟨b,bb,_,real⟩ := actual i iw
    exact uniq i b a real hit ▸ bb
  refine ⟨L,fn0_of_function_l k lf,?_⟩
  intro i a ia
  obtain ⟨iw,hit⟩ := (lr i a).mp ia
  obtain ⟨b,_,ib,same⟩ := actual i iw
  exact uniq i b a same hit ▸ ib

include W in
theorem gh_omega_closed_single {a : N.Domain} (one : ∀ b, N.mem b X ↔ b = a) :
    GhOmegaClosed e w X := by
  intro F ff
  obtain ⟨f,fn,read⟩ := ZF.exists_constantFunction W I (source:=w) ((one a).mpr rfl)
  refine ⟨f,fn0_of_function_l k fn,?_⟩
  intro i b ib
  obtain ⟨iw,rfl⟩ := (read i b).mp ib
  obtain ⟨v,vx,iv⟩ := ff.2.1 (e.map i) (e.mem.mpr iw)
  obtain ⟨c,cx,rfl⟩ := (e.full X v).mp vx
  exact (one c).mp cx ▸ iv

#print axioms gh_omega_closed_union
end UltimateL.Intro.RankMarker
