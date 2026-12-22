import UltimateL_RQRunCodes
import UltimateL_RQWordSystem
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # Extending a system from its tree to the full word space

Retract onto the closure of the accepted set. At the first exit, follow
a branch chosen once for the last live prefix. All later words have to
follow that very branch, including at nonstandard lengths.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R W H B x y s t κ : M.Domain}

set_predicate LastLive / lastLive_m (H x t) in M :=
  ⟪t ∈ H ∧ t ⊆ x ∧ ∀ s ∈ H, s ⊆ x → s ⊆ t⟫

private theorem last_live (real : Baire_d I w R) (ws : Fseq_space_d I w w W)
    (tree : Tree_d W H) (ne : ∃ t, M.mem t H) (hx : M.mem x R)
    (exit : ¬ Branch_d W H x) : ∃ t, LastLive H x t := by
  let zf := Z
  have fx := (real.2 x).mp hx
  have hw := real.1
  obtainₛ D,law := ⟪i ∈ w | ∃ v, Fn0_d(i,w,v) ∧ v ⊆ x ∧ v ∉ H⟫
  have nonempty : ∃ i, M.mem i D := by
    apply Classical.byContradiction
    intro no
    apply exit
    intro v vw vx
    obtain ⟨i,iw,fv⟩ := (ws v).mp vw
    exact Classical.byContradiction fun bad => no
      ⟨i,(law i).mpr ⟨iw,v,fn0_of_function_l K fv,vx,bad⟩⟩
  obtain ⟨n,nd,least⟩ := KP.mem_minimal_exists_d K nonempty
  obtain ⟨nw,v,fv,vx,bad⟩ := (law n).mp nd
  have pos : ∃ i, M.mem i n := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u,uh⟩ := ne
    apply bad
    refine tree.2 u uh v ((ws v).mpr ⟨n,nw,fn0_function_l K fv⟩) ?_
    intro p hp
    obtain ⟨i,hi,_⟩ := fv.1 p hp
    exact (no ⟨i,hi⟩).elim
  obtain ⟨m,mw,succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw pos
  obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z hw fx mw
  have tx := (ds_restrict_iff_l I ft fx.1).mp cut
  have live : M.mem t H := Classical.byContradiction fun no =>
    least m ((law m).mpr ⟨mw,t,fn0_of_function_l K ft,tx,no⟩) succ.predecessor_mem
  refine ⟨t,live,tx,?_⟩
  intro s sh sx
  obtain ⟨l,lw,fs⟩ := (ws s).mp (tree.1 _ sh)
  have fx' := fn0_of_function_l K fx
  have fs' := fn0_of_function_l K fs
  rcases (hw.isOrdinal K).compare_eq_l Z.1 lw nw with rfl | lt | gt
  · exact (bad (tree.2 _ sh v ((ws v).mpr ⟨_,lw,fn0_function_l K fv⟩)
      (BaseHit.prefix_mono Z fv fs' fx' vx sx fun _ h => h))).elim
  · apply BaseHit.prefix_mono Z fs' (fn0_of_function_l K ft) fx' sx tx
    rcases (succ l).mp lt with lm | eq
    · exact ((hw.isOrdinal K).mem mw).transitive.memberSubset lm
    · exact fun p hp => (eq p).mp hp
  · exact (bad (tree.2 _ sh v ((ws v).mpr ⟨_,nw,fn0_function_l K fv⟩)
      (BaseHit.prefix_mono Z fv fs' fx' vx sx (((hw.isOrdinal K).mem lw).transitive.memberSubset gt)))).elim

/-- The graph fixes all branches and makes the same choice at equivalent
exits. It preserves agreement on every internal initial segment. -/
theorem retract_live (real : Baire_d I w R) (ws : Fseq_space_d I w w W)
    (sub : M.MemberSubset B R) (ne : ∃ x, M.mem x B) :
    ∃ L F, Tree_d W L ∧ Fn0_d R R F ∧
      (∀ t, M.mem t L ↔ M.mem t W ∧ ∃ x, M.mem x B ∧ M.MemberSubset t x) ∧
      (∀ x y, Rd_entry_d x y F → Branch_d W L y ∧ (Branch_d W L x → x = y)) ∧
      ∀ x y x' y' s, Rd_entry_d x y F → Rd_entry_d x' y' F →
        M.mem s W → M.MemberSubset s x → M.MemberSubset s x' →
        (M.MemberSubset s y ∧ M.MemberSubset s y') ∨ y = y' := by
  let zf := Z
  obtainₛ L,live := ⟪s ∈ W | ∃ x ∈ B, s ⊆ x⟫
  have tree : Tree_d W L := by
    refine ⟨fun t ht => ((live _).mp ht).1,?_⟩
    intro t ht s sw st
    obtain ⟨_,x,b,tx⟩ := (live _).mp ht
    exact (live _).mpr ⟨sw,x,b,fun p hp => tx p (st p hp)⟩
  have ln : ∃ s, M.mem s L := by
    obtain ⟨r,rb⟩ := ne
    obtain ⟨o,_,ow⟩ := real.1.1.1
    have fr := (real.2 _).mp (sub r rb)
    obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z real.1 fr ow
    exact ⟨s,(live s).mpr ⟨(ws s).mpr ⟨o,ow,fs⟩,r,rb,(ds_restrict_iff_l I fs fr.1).mp cut⟩⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  let φ : BinarySchema 1 := {code := closedₛ (.forallE
    (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 1))))}
  have read s x : φ.denote ρ s x ↔ M.MemberSubset s x := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff]
    rfl
  obtain ⟨J,fj,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := L) (Y := B) (by
    intro t ht
    obtain ⟨_,x,b,tx⟩ := (live _).mp ht
    exact ⟨x,b,(read _ _).mpr tx⟩)
  obtainₛ (point) F,ff,law := ⟪x ∈ R ↦ y ∈ R |
    (Branch_d(W,L,x) ∧ x = y) ∨ (¬ Branch_d(W,L,x) ∧
      ∃ t, LastLive(L,x,t) ∧ rd_entry0_sat_l(t,y,J))⟫ using I
  case value =>
    intro x xr
    by_cases h : Branch_d W L x
    · exact ⟨x,xr,.inl ⟨h,rfl⟩,fun _ a => (a.resolve_right fun b => b.1 h).2⟩
    obtain ⟨t,a⟩ := last_live C real ws tree ln xr h
    obtain ⟨y,yb,ty⟩ := fj.2.2 t a.1
    refine ⟨y,sub _ yb,.inr ⟨h,t,a,ty⟩,?_⟩
    intro v b
    obtain ⟨_,s,c,sv⟩ := b.resolve_left fun d => h d.1
    have eq := Z.1.eq_of_same_members s t fun p =>
      ⟨a.2.2 _ c.1 c.2.1 p,c.2.2 _ a.1 a.2.1 p⟩
    exact fj.1.2 t y v ty (eq ▸ sv)
  have fix {x y} (xy : Rd_entry_d x y F) (s) (sl : M.mem s L) (sx : M.MemberSubset s x) :
      M.MemberSubset s y := by
    rcases ((law x y).mp xy).2 with ⟨_,rfl⟩ | ⟨_,t,a,ty⟩
    · exact sx
    · have ty' := (read _ _).mp (sel t y ty)
      exact fun p hp => ty' _ (a.2.2 s sl sx p hp)
  have before {x y s} (xy : Rd_entry_d x y F) (sw : M.mem s W) (sx : M.MemberSubset s x)
      (out : ¬ M.mem s L) : ∃ t, LastLive L s t ∧ Rd_entry_d t y J := by
    obtain ⟨xr,a⟩ := (law x y).mp xy
    obtain ⟨_,t,b,ty⟩ := a.resolve_left fun u => out (u.1 s sw sx)
    obtain ⟨i,iw,fs⟩ := (ws s).mp sw
    obtain ⟨k,kw,ft⟩ := (ws t).mp (tree.1 t b.1)
    have ts := (ds_prefix_compare_l I Z.1 (real.1.isOrdinal K) iw kw fs ft
      ((real.2 x).mp xr).1 sx b.2.1).resolve_left (fun st => out (tree.2 _ b.1 _ sw st))
    exact ⟨t,⟨b.1,ts,fun u ul us => b.2.2 u ul fun p hp => sx _ (us p hp)⟩,ty⟩
  refine ⟨L,F,tree,fn0_of_function_l K ff,live,?_,?_⟩
  · intro x y xy
    rcases ((law x y).mp xy).2 with ⟨h,rfl⟩ | ⟨h,t,_,ty⟩
    · exact ⟨h,fun _ => rfl⟩
    · exact ⟨fun s sw sy => (live s).mpr ⟨sw,y,fj.output_mem_of_pairMember ty,sy⟩,
        fun b => (h b).elim⟩
  · intro x y x' y' s xy xy' sw sx sx'
    by_cases h : M.mem s L
    · exact .inl ⟨fix xy s h sx,fix xy' s h sx'⟩
    obtain ⟨t,a,ty⟩ := before xy sw sx h
    obtain ⟨u,b,uy⟩ := before xy' sw sx' h
    have eq := Z.1.eq_of_same_members u t fun p =>
      ⟨a.2.2 _ b.1 b.2.1 p,b.2.2 _ a.1 a.2.1 p⟩
    exact .inr (fj.1.2 t y y' ty (eq ▸ uy))


/-- The original set is exactly the restriction of a total homogeneous
system to an internally closed set. For the empty set the Steel
inclusion can be proved separately without choosing any live branch. -/
theorem HomogeneousOnTree.extend (real : Baire_d I w R) (sub : M.MemberSubset B R)
    (ne : ∃ x, M.mem x B) (hom : HomogeneousOnTree Z w R B κ) :
    ∃ W L A, Fseq_space_d I w w W ∧ Tree_d W L ∧ M.MemberSubset A R ∧
      Homogeneous (M := M) w R A κ ∧
      ∀ x, M.mem x R → (M.mem x B ↔ Branch_d W L x ∧ M.mem x A) := by
  let zf := Z
  obtain ⟨P,W,H,U,G,ws,_,fg,good,path⟩ := hom
  obtain ⟨L,F,tl,ff,live,ret,same⟩ := retract_live C real ws sub ne
  have hw := real.1
  have hL : M.MemberSubset L H := by
    intro t ht
    obtain ⟨tw,x,b,tx⟩ := (live t).mp ht
    exact (path x (sub x b)).1 b t tw tx
  have mapped x y (xy : Rd_entry_d x y F) : Branch_d W H y :=
    fun s sw sy => hL s ((ret x y xy).1 s sw sy)
  have agreement {x y x' y' n s t v : M.Domain} (xy : Rd_entry_d x y F)
      (xy' : Rd_entry_d x' y' F) (sw : M.mem s W)
      (fs : Fn0_d n w s) (sx : M.MemberSubset s x) (sx' : M.MemberSubset s x')
      (ft : Fn0_d n w t) (ty : M.MemberSubset t y)
      (fv : Fn0_d n w v) (vy : M.MemberSubset v y') : t = v := by
    have unique {i a b : M.Domain} (hi : M.mem i R) (fa : Fn0_d n w a)
        (ai : M.MemberSubset a i) (fb : Fn0_d n w b) (bi : M.MemberSubset b i) : a = b :=
      BaseHit.same_length Z fa fb (BaseHit.prefix_mono Z fa fb
        (fn0_of_function_l K ((real.2 i).mp hi)) ai bi (fun _ h => h))
    rcases same _ _ _ _ _ xy xy' sw sx sx' with ⟨a,b⟩ | rfl
    · exact (unique (ff.bound_l xy).2 ft ty fs a).trans
        (unique (ff.bound_l xy').2 fs b fv vy)
    · exact unique (ff.bound_l xy).2 ft ty fv vy
  obtainₛ (point) G',fg',law := ⟪s ∈ W ↦ μ ∈ U | ∃ n x y t,
    Fn0_d(n,w,s) ∧ s ⊆ x ∧ rd_entry0_sat_l(x,y,F) ∧ Fn0_d(n,w,t) ∧ t ⊆ y ∧
    rd_entry0_sat_l(t,μ,G)⟫ using I
  case value =>
    intro s sw
    obtain ⟨n,nw,f⟩ := (ws s).mp sw
    have fs := fn0_of_function_l K f
    obtain ⟨x,fx,cut,_⟩ := ds_extend_l I Z hw nw f nw
    have sx := (ds_restrict_iff_l I f fx.1).mp cut
    obtain ⟨y,yr,xy⟩ := ff.2.1 x ((real.2 x).mpr fx)
    have fy := (real.2 y).mp yr
    obtain ⟨t,g,c,_⟩ := ds_prefix_l I Z hw fy nw
    have ft := fn0_of_function_l K g
    have ty := (ds_restrict_iff_l I g fy.1).mp c
    obtain ⟨μ,hu,tm⟩ := fg.2.1 t (mapped x y xy t ((ws t).mpr ⟨n,nw,g⟩) ty)
    refine ⟨μ,hu,⟨n,x,y,t,fs,sx,xy,ft,ty,tm⟩,?_⟩
    rintro ν ⟨n',x',y',v,fs',sx',xy',fv,vy,vn⟩
    obtain rfl := fs'.domain_eq_l Z.1 fs
    obtain rfl := agreement xy xy' sw fs sx sx' ft ty fv vy
    exact unique_edge fg tm vn
  obtainₛ A,mem := ⟪x ∈ R | ∃ y ∈ B, rd_entry0_sat_l(x,y,F)⟫
  have transfer x y (xy : Rd_entry_d x y F) : M.mem x A ↔ M.mem y B := by
    refine (mem x).trans ⟨?_,fun h => ⟨(ff.bound_l xy).1,y,h,xy⟩⟩
    rintro ⟨_,v,h,xv⟩
    exact unique_edge ff xv xy ▸ h
  refine ⟨W,L,A,ws,tl,fun x h => ((mem x).mp h).1,?_,?_⟩
  · refine ⟨P,W,U,G',?_,fn0_of_function_l K fg',?_,?_⟩
    · intro s
      exact (ws s).trans ⟨fun ⟨n,nw,f⟩ => ⟨n,nw,fn0_of_function_l K f⟩,
        fun ⟨n,nw,f⟩ => ⟨n,nw,fn0_function_l K f⟩⟩
    · intro n s μ nw fs sm
      obtain ⟨_,m,_,_,t,f,_,_,ft,_,tm⟩ := (law s μ).mp sm
      obtain rfl := f.domain_eq_l Z.1 fs
      exact good _ t μ nw ft tm
    intro x hx
    obtain ⟨y,yr,xy⟩ := ff.2.1 x hx
    obtain ⟨N,fn,read,coh,test⟩ := (path y yr).2 (mapped x y xy)
    refine ⟨N,fn,?_,coh,(transfer x y xy).trans test⟩
    intro n s μ nw fs sx sm
    obtain ⟨sw,m,x',y',v,f,sx',xy',fv,vy,vn⟩ := (law s μ).mp sm
    obtain rfl := f.domain_eq_l Z.1 fs
    have fy := (real.2 y).mp yr
    obtain ⟨t,g,c,_⟩ := ds_prefix_l I Z hw fy nw
    have ft := fn0_of_function_l K g
    have ty := (ds_restrict_iff_l I g fy.1).mp c
    obtain rfl := agreement xy xy' sw fs sx sx' ft ty fv vy
    exact (read _ _ μ nw ft ty).mp vn
  · intro x hx
    obtain ⟨y,_,xy⟩ := ff.2.1 x hx
    have eq (h : Branch_d W L x) : M.mem x A ↔ M.mem x B := by
      obtain rfl := (ret x y xy).2 h
      exact transfer _ _ xy
    refine ⟨fun xb => ?_,fun a => (eq a.1).mp a.2⟩
    have h : Branch_d W L x := fun s sw sx => (live s).mpr ⟨sw,x,xb,sx⟩
    exact ⟨h,(eq h).mpr xb⟩

end UltimateL.Sealing.Measure.Word
