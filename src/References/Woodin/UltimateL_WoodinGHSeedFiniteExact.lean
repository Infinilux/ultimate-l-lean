import UltimateL_WoodinGHSeedFiniteColumns

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ)

set_option maxHeartbeats 2200000 in
include Z real ad dc th in
/-- If the source really dedicates only the specified labels to the
finite seed extension, the constructed presented code protects that
whole frame in a monotone vote. The condition is on the source naming,
not on formulas or witness choice in the slices. -/
theorem gh_presented_protected_seed_extension_exact {f g C A p S B R0 E L U P T F H : M.Domain}
    (idx : Kc_index_d J w f g) {t : M.Domain → M.Domain}
    (lab : GhLabels (M := M) w C t) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (pair : Pair_d M p A R)
    (pre : GhPresented Z w R θ A) (base : GhPresented Z w R θ B)
    (source : Wc_map_d R P T F) (common : Wc_map_d L R0 U H)
    (lr : M.MemberSubset L R) (ru : M.MemberSubset R U)
    (sourceRead : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (baseRead : ∀ a b, Rd_entry_d a b R0 ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c B)
    (baseEnds : ∀ a b, Rd_entry_d a b R0 → M.mem a L ∧ M.mem b L)
    (baseSub : M.MemberSubset B E)
    (sourceEdge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem x y))
    (baseEdge : ∀ a b x y, Rd_entry_d a x H → Rd_entry_d b y H →
      (Rd_entry_d a b R0 ↔ M.mem x y))
    (up : ∀ a v, Rd_entry_d a v H → Rd_entry_d a v F)
    (exclusive : ∀ a v, Rd_entry_d a v F → M.mem v U → M.mem a L)
    (q : Fin 4 → M.Domain) (qr : ∀ i, M.mem (q i) R)
    (named : ∀ i, Rd_entry_d (q i) ([A,R,p,S].get i) F)
    (newExclusive : ∀ a i, Rd_entry_d a ([A,R,p,S].get i) F →
      M.mem a L ∨ ∃ j, a = q j)
    (oldRead : ∀ i a, GhAnchorInside (M := M) w R f g t ([A,R,p,S].get i) a ↔
      ∃ v, M.mem v ([A,R,p,S].get i) ∧ Rd_entry_d a v H) :
    ∃ D, GhPresented Z w R θ D ∧ M.MemberSubset B D ∧ M.MemberSubset D E ∧
      (∃ W L' Q G, Wc_map_d L' Q W G ∧ M.MemberSubset L' R ∧
        (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
          ∃ c, GhCodePair w f g a b c ∧ M.mem c D) ∧
        (∀ a b, Rd_entry_d a b Q → M.mem a L' ∧ M.mem b L') ∧
        (∀ a b x y, Rd_entry_d a x G → Rd_entry_d b y G → (Rd_entry_d a b Q ↔ M.mem x y)) ∧
        (∀ a x, Rd_entry_d a x H → Rd_entry_d a x G) ∧
        (∀ z, M.mem z W ↔ M.mem z U ∨ ∃ i : Fin 4, z = [A,R,p,S].get i)) ∧
      ∀ Y, M.MemberSubset D Y → M.MemberSubset Y E → ∃ Q V G, Wc_map_d R Q V G ∧
        (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
          ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
        (∀ i, Rd_entry_d (q i) ([A,R,p,S].get i) G) := by
  let vals : Fin 4 → M.Domain := fun i => [A,R,p,S].get i
  obtain ⟨p',p'pair,_,_,_,_,V₀,vt,val⟩ := gh_seed_fin_extension Z ar seed common.transitive ru
  have heq : p' = p := Z.1.eq_of_same_members p' p (fun v => (p'pair v).trans (pair v).symm)
  subst p'
  obtain ⟨p',D,p'pair,dp,bd,shape,dread⟩ := gh_presented_seed_finite_columns Z real ad dc th
    idx lab seed pre base q
  have heq : p' = p := Z.1.eq_of_same_members p' p (fun v => (p'pair v).trans (pair v).symm)
  subst p'
  let qa := q 0
  let qr' := q 1
  let qp := q 2
  let qs := q 3
  obtainₛ U₁,u₁ := ⟪{qa,qr'}⟫
  obtainₛ U₂,u₂ := ⟪{qp,qs}⟫
  obtainₛ L₁,ll₁ := ⟪L ∪ U₁⟫
  obtainₛ L₂,ll₂ := ⟪L₁ ∪ U₂⟫
  have domain a : M.mem a L₂ ↔ M.mem a L ∨ ∃ i, a = q i := by
    rw [ll₂,ll₁,u₁,u₂]
    constructor
    · rintro ((al|a₀|a₁)|a₂|a₃)
      · exact .inl al
      · exact .inr ⟨0,a₀⟩
      · exact .inr ⟨1,a₁⟩
      · exact .inr ⟨2,a₂⟩
      · exact .inr ⟨3,a₃⟩
    · rintro (al|⟨i,h⟩)
      · exact .inl (.inl al)
      refine Fin.cases (fun e => .inl (.inr (.inl e)))
        (Fin.cases (fun e => .inl (.inr (.inr e)))
          (Fin.cases (fun e => .inr (.inl e))
            (Fin.cases (fun e => .inr (.inr e)) (fun j => j.elim0)))) i h
  have sub : M.MemberSubset L₂ R := by
    intro a al
    rcases (domain a).mp al with h|⟨i,rfl⟩
    · exact lr a h
    · exact qr i
  have preimage a x (ax : Rd_entry_d a x F) : M.mem a L₂ ↔ M.mem x V₀ := by
    constructor
    · intro al
      rcases (domain a).mp al with al|⟨i,rfl⟩
      · obtain ⟨y,yu,ay⟩ := common.function.2.1 a al
        exact (val x).mpr (.inl ((fn0_function_l K source.function).1.2 a y x (up a y ay) ax ▸ yu))
      · have eq := (fn0_function_l K source.function).1.2 (q i) (vals i) x (named i) ax
        exact (val x).mpr (.inr ⟨i,eq.symm⟩)
    · intro xv
      rcases (val x).mp xv with xu|⟨i,rfl⟩
      · exact (domain a).mpr (.inl (exclusive a x ax xu))
      · exact (domain a).mpr (newExclusive a i ax)
  have closed a b (ar' : M.mem a R) (bl : M.mem b L₂) (ab : Rd_entry_d a b P) :
      M.mem a L₂ := by
    obtain ⟨x,_,ax⟩ := source.function.2.1 a ar'
    obtain ⟨y,_,by'⟩ := source.function.2.1 b (sub b bl)
    exact (preimage a x ax).mpr (vt y ((preimage b y by').mp bl) x ((sourceEdge a b x y ax by').mp ab))
  have ds : M.MemberSubset D E := by
    intro c cd
    rcases shape c cd with cb|⟨a,ar',b,br,p',i,rfl,old|⟨j,rfl,mem⟩⟩
    · exact baseSub c cb
    · obtain ⟨v,vi,av⟩ := (oldRead i a).mp old
      exact (gh_native_pair_truth Z real idx ar' (qr i) p' sourceRead).mp
        ((sourceEdge a (q i) v (vals i) (up a v av) (named i)).mpr vi)
    · exact (gh_native_pair_truth Z real idx (qr j) (qr i) p' sourceRead).mp
        ((sourceEdge (q j) (q i) (vals j) (vals i) (named j) (named i)).mpr mem)
  have kept a b (al : M.mem a L₂) (bl : M.mem b L₂) (ab : Rd_entry_d a b P) :
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D := by
    obtain ⟨ar',br,c,p',_⟩ := (sourceRead a b).mp ab
    refine ⟨c,p', (dread a b c ar' br p').mpr ?_⟩
    obtain ⟨x,_,ax⟩ := source.function.2.1 a ar'
    rcases (domain b).mp bl with bold|⟨i,rfl⟩
    · obtain ⟨y,yU,by'⟩ := common.function.2.1 b bold
      have xy := (sourceEdge a b x y ax (up b y by')).mp ab
      have aold := exclusive a x ax (common.transitive y yU x xy)
      obtain ⟨x',_,ax'⟩ := common.function.2.1 a aold
      have eq := (fn0_function_l K source.function).1.2 a x' x (up a x' ax') ax
      exact .inl ((gh_native_pair_truth Z real idx ar' br p' baseRead).mp
        ((baseEdge a b x' y ax' by').mpr (eq.symm ▸ xy)))
    · have xy := (sourceEdge a (q i) x (vals i) ax (named i)).mp ab
      refine .inr ⟨i,rfl,?_⟩
      rcases (domain a).mp al with aold|⟨j,rfl⟩
      · obtain ⟨x',_,ax'⟩ := common.function.2.1 a aold
        have eq := (fn0_function_l K source.function).1.2 a x' x (up a x' ax') ax
        exact .inl ((oldRead i a).mpr ⟨x',eq.symm ▸ xy,ax'⟩)
      · have eq := (fn0_function_l K source.function).1.2 (q j) (vals j) x (named j) ax
        exact .inr ⟨j,rfl,(show M.mem (vals j) (vals i) from by rw [eq]; exact xy)⟩
  have bothIn a b Q (readQ : ∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c D) (ab : Rd_entry_d a b Q) : M.mem a L₂ ∧ M.mem b L₂ := by
    obtain ⟨ar',br,c,p',cd⟩ := (readQ a b).mp ab
    rcases (dread a b c ar' br p').mp cd with bc|⟨i,rfl,ae⟩
    · obtain ⟨al,bl⟩ := baseEnds a b ((baseRead a b).mpr ⟨ar',br,c,p',bc⟩)
      exact ⟨(domain a).mpr (.inl al),(domain b).mpr (.inl bl)⟩
    · refine ⟨?_,(domain _).mpr (.inr ⟨i,rfl⟩)⟩
      rcases ae with ae|⟨j,rfl,_⟩
      · obtain ⟨v,_,av⟩ := (oldRead i a).mp ae
        exact (domain a).mpr (.inl (common.function.bound_l av).1)
      · exact (domain _).mpr (.inr ⟨j,rfl⟩)
  refine ⟨D,dp,bd,ds,?_,?_⟩
  · obtain ⟨Q,V,G,wf,qr,keep⟩ := gh_collapse_of_mono_slice Z source sourceRead sub closed kept
      (fun _ h => h) ds
    have both : V = V₀ := by
      apply Z.1.eq_of_same_members
      intro x
      constructor
      · intro xv
        obtain ⟨a,ar',ax⟩ := wf.onto x xv
        by_cases al : M.mem a L₂
        · exact (preimage a x ((keep a x al).mpr ax)).mp al
        · obtain ⟨b,bw,min⟩ := KP.mem_minimal_exists_d K
            (show ∃ z, M.mem z V₀ from ⟨S,(val _).mpr (.inr ⟨3,rfl⟩)⟩)
          have b_empty c (cb : M.mem c b) : False := min c (vt b bw c cb) cb
          have x_empty c (cx : M.mem c x) : False := by
            obtain ⟨a',_,edge',_⟩ := (wf.graph_l.2 a x ax).2.2 c |>.mp cx
            exact al (bothIn a' a Q qr edge').2
          have eq : x = b := Z.1.eq_of_same_members _ _ (fun c => iff_of_false (x_empty c) (b_empty c))
          exact eq.symm ▸ bw
      · intro xv
        obtain ⟨a,_,ax⟩ := source.onto x (by
          rcases (val x).mp xv with xu|⟨j,rfl⟩
          · obtain ⟨c,_,cx⟩ := common.onto x xu
            exact (source.function.bound_l (up c x cx)).2
          · exact (source.function.bound_l (named j)).2)
        exact (wf.function.bound_l ((keep a x ((preimage a x ax).mpr xv)).mp ax)).2
    subst V
    obtainₛ (point) H₂,h₂,hread := ⟪a ∈ L₂ ↦ x ∈ V₀ | rd_entry0_sat_l(a,x,G)⟫ using J
    case value =>
      intro a al
      obtain ⟨x,xw,ax⟩ := wf.function.2.1 a (sub a al)
      exact ⟨x,xw,ax,fun y ay => (fn0_function_l K wf.function).1.2 _ _ _ ax ay⟩
    have onto₂ x (xw : M.mem x V₀) : ∃ a, M.mem a L₂ ∧ Rd_entry_d a x H₂ := by
      obtain ⟨a,_,ax⟩ := source.onto x (by
        rcases (val x).mp xw with xu|⟨j,rfl⟩
        · obtain ⟨c,_,cx⟩ := common.onto x xu
          exact (source.function.bound_l (up c x cx)).2
        · exact (source.function.bound_l (named j)).2)
      have al := (preimage a x ax).mpr xw
      exact ⟨a,al,(hread a x).mpr ⟨al,(keep a x al).mp ax⟩⟩
    have wf₂ : Wc_map_d L₂ Q V₀ H₂ := by
      refine ⟨vt,fn0_of_function_l K h₂,onto₂,?_⟩
      intro a al x xv ax y yv
      refine (wf.equation a (sub a al) x xv ((hread a x).mp ax).2 y yv).trans ⟨?_,?_⟩
      · rintro ⟨b,_,ba,by'⟩
        have bl := (bothIn b a Q qr ba).1
        exact ⟨b,bl,ba,(hread b y).mpr ⟨bl,by'⟩⟩
      · rintro ⟨b,bl,ba,by'⟩
        exact ⟨b,sub b bl,ba,((hread b y).mp by').2⟩
    refine ⟨V₀,L₂,Q,H₂,wf₂,sub,qr,(fun a b => bothIn a b Q qr),?_,?_,val⟩
    · intro a b x y ax by'
      obtain ⟨al,ax'⟩ := (hread a x).mp ax
      obtain ⟨bl,by''⟩ := (hread b y).mp by'
      have ax'F := (keep a x al).mpr ax'
      have by'F := (keep b y bl).mpr by''
      refine (Iff.trans ?_ (sourceEdge a b x y ax'F by'F))
      constructor
      · intro ab
        obtain ⟨ar',br,c,pa,cd⟩ := (qr a b).mp ab
        exact (sourceRead a b).mpr ⟨ar',br,c,pa,ds c cd⟩
      · intro ab
        obtain ⟨c,pc,cd⟩ := kept a b al bl ab
        exact (qr a b).mpr ⟨sub a al,sub b bl,c,pc,cd⟩
    · intro a x ax
      have al := (domain a).mpr (.inl (common.function.bound_l ax).1)
      exact (hread a x).mpr ⟨al,(keep a x al).mp (up a x ax)⟩
  · intro Y dy ye
    obtain ⟨Q,V,G,qwf,qread,keep⟩ := gh_collapse_of_mono_slice Z source sourceRead sub closed kept dy ye
    exact ⟨Q,V,G,qwf,qread,fun i => (keep (q i) (vals i) ((domain (q i)).mpr (.inr ⟨i,rfl⟩))).mp (named i)⟩

#print axioms gh_presented_protected_seed_extension_exact
end UltimateL.Intro.RankMarker
