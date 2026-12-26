import RouteAAuthenticNative
/- Source restriction of cff81c52 project declarations, all original bodies. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_rud_update (f i x g : (N).Domain) :
    Senv_update_d I f i x g ↔ Senv_update_d J f.val i.val x.val g.val := by
  have en := rt_entry_l tr nt Z.1
  have localEq (a b : (N).Domain) : a = b ↔ a.val = b.val :=
    ⟨congrArg Subtype.val,Subtype.ext⟩
  refine and_congr (rt_relation_l Z.1 (KP.exists_pair K) tr nt P g) ?_
  constructor
  · intro h j y
    constructor
    · intro jg
      have jy := rd_entry_transitive_l tr g.property jg
      let a : (N).Domain := ⟨j,jy.1⟩
      let b : (N).Domain := ⟨y,jy.2⟩
      rcases (h a b).mp ((en a b g).mpr jg) with ⟨e,k⟩|⟨e,k⟩
      · exact .inl ⟨(localEq a i).mp e,(localEq b x).mp k⟩
      exact .inr ⟨fun eq => e ((localEq a i).mpr eq),(en a b f).mp k⟩
    rintro (⟨rfl,rfl⟩|⟨ne,jf⟩)
    · exact (en i x g).mp ((h i x).mpr (.inl ⟨rfl,rfl⟩))
    have jy := rd_entry_transitive_l tr f.property jf
    let a : (N).Domain := ⟨j,jy.1⟩
    let b : (N).Domain := ⟨y,jy.2⟩
    exact (en a b g).mp ((h a b).mpr (.inr ⟨fun eq => ne ((localEq a i).mp eq),(en a b f).mpr jf⟩))
  intro h j y
  exact (en j y g).trans ((h j.val y.val).trans
    (or_congr (and_congr (localEq j i).symm (localEq y x).symm)
      (and_congr (not_congr (localEq j i).symm) (en j y f).symm)))

theorem gh_rud_fill (w u n s f : (N).Domain) :
    Senv_fill_d I w u n s f ↔ Senv_fill_d J w.val u.val n.val s.val f.val := by
  have en := rt_entry_l tr nt Z.1
  refine and_congr (rt_relation_l Z.1 (KP.exists_pair K) tr nt P f) ?_
  constructor
  · intro h i x
    constructor
    · intro ix
      have own := rd_entry_transitive_l tr f.property ix
      let a : (N).Domain := ⟨i,own.1⟩
      let b : (N).Domain := ⟨x,own.2⟩
      obtain ⟨iw,hx⟩ := (h a b).mp ((en a b f).mpr ix)
      exact ⟨iw,hx.imp (fun ⟨hi,e⟩ => ⟨hi,(en a b s).mp e⟩)
        (fun ⟨hi,e⟩ => ⟨hi,congrArg Subtype.val e⟩)⟩
    rintro ⟨iw,⟨hi,ix⟩|⟨hi,e⟩⟩
    · have own := rd_entry_transitive_l tr s.property ix
      let a : (N).Domain := ⟨i,own.1⟩
      let b : (N).Domain := ⟨x,own.2⟩
      exact (en a b f).mp ((h a b).mpr ⟨iw,.inl ⟨hi,(en a b s).mpr ix⟩⟩)
    subst x
    let a : (N).Domain := ⟨i,tr w.val w.property i iw⟩
    exact (en a u f).mp ((h a u).mpr ⟨iw,.inr ⟨hi,rfl⟩⟩)
  intro h i x
  exact (en i x f).trans ((h i.val x.val).trans (and_congr Iff.rfl
    (or_congr (and_congr Iff.rfl (en i x s).symm)
      (and_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩))))

set_option maxHeartbeats 1200000 in
theorem gh_rud_sarg (k : Nat) (X R H f i j : (N).Domain) :
    Sarg_d I k X R H f i j ↔ Sarg_d J k X.val R.val H.val f.val i.val j.val := by
  have en := rt_entry_l tr nt Z.1
  unfold Sarg_d
  split
  · constructor
    · rintro ⟨x,y,ix,jy,xy⟩
      exact ⟨x.val,y.val,(en i x f).mp ix,(en j y f).mp jy,(en x y R).mp xy⟩
    rintro ⟨x,y,ix,jy,xy⟩
    let a : (N).Domain := ⟨x,(rd_entry_transitive_l tr f.property ix).2⟩
    let b : (N).Domain := ⟨y,(rd_entry_transitive_l tr f.property jy).2⟩
    exact ⟨a,b,(en i a f).mpr ix,(en j b f).mpr jy,(en a b R).mpr xy⟩
  split
  · constructor
    · rintro ⟨x,ix,jx⟩
      exact ⟨x.val,(en i x f).mp ix,(en j x f).mp jx⟩
    rintro ⟨x,ix,jx⟩
    let a : (N).Domain := ⟨x,(rd_entry_transitive_l tr f.property ix).2⟩
    exact ⟨a,(en i a f).mpr ix,(en j a f).mpr jx⟩
  split
  · constructor
    · rintro ⟨A,B,ia,jb,miss⟩
      exact ⟨A.val,B.val,(en i A H).mp ia,(en j B H).mp jb,miss⟩
    rintro ⟨A,B,ia,jb,miss⟩
    let a : (N).Domain := ⟨A,(rd_entry_transitive_l tr H.property ia).2⟩
    let b : (N).Domain := ⟨B,(rd_entry_transitive_l tr H.property jb).2⟩
    exact ⟨a,b,(en i a H).mpr ia,(en j b H).mpr jb,miss⟩
  constructor
  · rintro ⟨A,ja,x,g,xX,up,ga⟩
    exact ⟨A.val,(en j A H).mp ja,x.val,g.val,xX,(gh_rud_update Z tr nt rud f i x g).mp up,ga⟩
  rintro ⟨A,ja,x,g,xX,up,ga⟩
  let a : (N).Domain := ⟨A,(rd_entry_transitive_l tr H.property ja).2⟩
  let y : (N).Domain := ⟨x,tr X.val X.property x xX⟩
  let h : (N).Domain := ⟨g,tr A a.property g ga⟩
  exact ⟨a,(en j a H).mpr ja,y,h,xX,(gh_rud_update Z tr nt rud f i y h).mpr up,ga⟩

theorem gh_rud_snode (X R H c f : (N).Domain) :
    Snode_d I X R H c f ↔ Snode_d J X.val R.val H.val c.val f.val := by
  have op := rt_sop_l Z.1 (KP.exists_pair K) tr nt P
  have arg := gh_rud_sarg Z tr nt rud
  constructor
  · rintro ⟨k,i,j,ij,hit⟩
    exact ⟨k,i.val,j.val,(op k.val c i j).mp ij,(arg k.val X R H f i j).mp hit⟩
  rintro ⟨k,i,j,ij,hit⟩
  have save := ij
  obtain ⟨a,_,_,aij,ca⟩ := ij
  have inT := aij.mem_l M tr (ca.mem_l M tr c.property).2
  let i' : (N).Domain := ⟨i,inT.1⟩
  let j' : (N).Domain := ⟨j,inT.2⟩
  exact ⟨k,i',j',(op k.val c i' j').mpr save,(arg k.val X R H f i' j').mpr hit⟩

theorem gh_rud_seval_at (X R F H f : (N).Domain) :
    Seval_at_d I X R F H f ↔ Seval_at_d J X.val R.val F.val H.val f.val := by
  have en := rt_entry_l tr nt Z.1
  have dom := rt_domain_l Z.1 (KP.exists_pair K) tr nt P
  constructor
  · rintro ⟨k,c,d,e,h⟩
    exact ⟨k.val,c.val,(dom k H).mp d,(en k c F).mp e,(gh_rud_snode Z tr nt rud X R H c f).mp h⟩
  rintro ⟨k,c,d,e,h⟩
  have own := rd_entry_transitive_l tr F.property e
  let a : (N).Domain := ⟨k,own.1⟩
  let b : (N).Domain := ⟨c,own.2⟩
  exact ⟨a,b,(dom a H).mpr d,(en a b F).mpr e,(gh_rud_snode Z tr nt rud X R H b f).mpr h⟩

theorem gh_rud_seval_step (X R E F H Y : (N).Domain) :
    Seval_step_d I X R E F H Y ↔ Seval_step_d J X.val R.val E.val F.val H.val Y.val := by
  have at' := gh_rud_seval_at Z tr nt rud X R F H
  constructor
  · intro step f
    constructor
    · intro fy
      let a : (N).Domain := ⟨f,tr Y.val Y.property f fy⟩
      obtain ⟨fe,h⟩ := (step a).mp fy
      exact ⟨fe,(at' a).mp h⟩
    rintro ⟨fe,h⟩
    let a : (N).Domain := ⟨f,tr E.val E.property f fe⟩
    exact (step a).mpr ⟨fe,(at' a).mpr h⟩
  intro step f
  exact (step f.val).trans (and_congr Iff.rfl (at' f).symm)

theorem gh_rud_seval (X R E F n H : (N).Domain) :
    Seval_d I X R E F n H ↔ Seval_d J X.val R.val E.val F.val n.val H.val := by
  have en := rt_entry_l tr nt Z.1
  have rr := rt_restriction_l Z.1 (KP.exists_pair K) tr nt P
  have step := gh_rud_seval_step Z tr nt rud X R E F
  refine and_congr (rt_sequence_l K tr nt P H n) ?_
  constructor
  · intro rec' i hi y iy
    have own := rd_entry_transitive_l tr H.property iy
    let a : (N).Domain := ⟨i,own.1⟩
    let b : (N).Domain := ⟨y,own.2⟩
    obtain ⟨L,r,s⟩ := rec' a hi b ((en a b H).mpr iy)
    exact ⟨L.val,(rr L H a).mp r,(step L b).mp s⟩
  intro rec' i hi y iy
  obtain ⟨L,r,s⟩ := rec' i.val hi y.val ((en i y H).mp iy)
  obtain ⟨B,bt,ran⟩ := rud.exists_l K .range H.property H.property H.property
  obtain ⟨G,gt,gr⟩ := gh_rud_restriction Z rud H.property i.property bt
  have eq : G = L := Z.1.eq_of_same_members G L (fun p => by
    constructor
    · intro pg
      obtain ⟨a,ha,b,_,hp⟩ := gr.2.1 p pg
      obtain ⟨q,hq,ql⟩ := (r.2 a b).mpr ⟨ha,p,hp,gr.1 p pg⟩
      exact (J).unique hp hq ▸ ql
    intro pl
    obtain ⟨a,b,hp⟩ := r.1 p pl
    obtain ⟨ha,he⟩ := (r.2 a b).mp ⟨p,hp,pl⟩
    obtain ⟨q,hq,qg⟩ := (gr.2.2 a ha b ((ran b).mpr ⟨a,he⟩)).mpr he
    exact (J).unique hp hq ▸ qg)
  subst G
  let l : (N).Domain := ⟨L,gt⟩
  exact ⟨l,(rr l H i).mpr r,(step l y).mpr s⟩

theorem gh_assignments_read (w X E : (N).Domain) :
    (N).IsFunctionSpace I E w X ↔ GhRelativeAssignments Z T w.val X.val E.val := by
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  exact ⟨fun h => ⟨E.property,fun _ ht => (h ⟨_,ht⟩).trans (fn ⟨_,ht⟩ w X)⟩,
    fun h x => (h.2 x.val x.property).trans (fn x w X).symm⟩

theorem gh_assignments_restrict {U w X E : M.Domain}
    (tu : M.MemberSubset T U) (et : M.mem E T) (h : GhRelativeAssignments Z U w X E) :
    GhRelativeAssignments Z T w X E := ⟨et,fun x xt => h.2 x (tu x xt)⟩

theorem gh_assignments_unique {w X D E : M.Domain}
    (d : GhRelativeAssignments Z T w X D) (e : GhRelativeAssignments Z T w X E)
    (trans : M.TransitiveSet T) : D = E :=
  Z.1.eq_of_same_members D E (fun y => by
    by_cases h : M.mem y T
    · exact (d.2 y h).trans (e.2 y h).symm
    exact iff_of_false (fun hd => h (trans D d.1 y hd)) (fun he => h (trans E e.1 y he)))


set_option maxHeartbeats 2000000 in
theorem gh_fixed_local_read (w X e a s x : (N).Domain) :
    Ssk_mem_d I w X e a e s x ↔
      ∃ E, GhRelativeAssignments Z T w.val X.val E ∧
        GhFixedLocal Z T w.val X.val e.val a.val s.val x.val E := by
  have mf := rt_smem_l Z.1 (KP.exists_pair K) tr nt P
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  have fill := gh_rud_fill Z tr nt rud
  have up := gh_rud_update Z tr nt rud
  have syn := rt_sformula_l K tr nt P
  have eval := gh_rud_seval Z tr nt rud
  have en := rt_entry_l tr nt Z.1
  constructor
  · rintro ⟨c,R,sm,xx,n,f,g,nw,sf,hf,hg,X',R',E,m,F,k,mdl,form,space,H,Y,tab,ky,gy⟩
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm.1 mdl
    exact ⟨E.val,(gh_assignments_read Z tr nt rud w X E).mp space,
      c.val,R.val,n.val,f.val,g.val,m.val,F.val,k.val,H.val,Y.val,
      c.property,R.property,n.property,f.property,g.property,m.property,F.property,k.property,H.property,Y.property,
      (mf c X R).mp sm,xx,nw,(fn s n X).mp sf,(fill w e n s f).mp hf,
      (up f e x g).mp hg,(syn w a m F k).mp form,(eval X R E F m H).mp tab,(en k Y H).mp ky,gy⟩
  rintro ⟨E,space,c,R,n,f,g,m,F,k,H,Y,ct,rt,nt',ft,gt,mt,Ft,kt,Ht,Yt,sm,xx,nw,sf,hf,hg,form,tab,ky,gy⟩
  let E' : (N).Domain := ⟨E,space.1⟩
  let c' : (N).Domain := ⟨c,ct⟩
  let R' : (N).Domain := ⟨R,rt⟩
  let n' : (N).Domain := ⟨n,nt'⟩
  let f' : (N).Domain := ⟨f,ft⟩
  let g' : (N).Domain := ⟨g,gt⟩
  let m' : (N).Domain := ⟨m,mt⟩
  let F' : (N).Domain := ⟨F,Ft⟩
  let k' : (N).Domain := ⟨k,kt⟩
  let H' : (N).Domain := ⟨H,Ht⟩
  let Y' : (N).Domain := ⟨Y,Yt⟩
  have sm' := (mf c' X R').mpr sm
  exact ⟨c',R',sm',xx,n',f',g',nw,(fn s n' X).mpr sf,(fill w e n' s f').mpr hf,
    (up f' e x g').mpr hg,X,R',E',m',F',k',sm'.1,(syn w a m' F' k').mpr form,
    (gh_assignments_read Z tr nt rud w X E').mpr space,
    H',Y',(eval X R' E' F' m' H').mpr tab,(en k' Y' H').mpr ky,gy⟩

theorem gh_fixed_local_mono {U w X e a s x E : M.Domain} (tu : M.MemberSubset T U)
    (h : GhFixedLocal Z T w X e a s x E) : GhFixedLocal Z U w X e a s x E := by
  obtain ⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt',ft,gt,mt,Ft,kt,Ht,Yt,rest⟩ := h
  exact ⟨c,R,n,f,g,m,F,k,H,Y,tu c ct,tu R rt,tu n nt',tu f ft,tu g gt,tu m mt,tu F Ft,
    tu k kt,tu H Ht,tu Y Yt,rest⟩

/-- Once the actual assignment space E is retained, the exclusion clause
inside Od_local can be checked against the positive rows for this same E. -/
theorem gh_od_local_read (w X e a s x : (N).Domain) :
    Od_local_d I w X e a s x ↔
      ∃ E, GhRelativeAssignments Z T w.val X.val E ∧
        GhFixedLocal Z T w.val X.val e.val a.val s.val x.val E ∧
        ∀ y, M.mem y T → GhFixedLocal Z T w.val X.val e.val a.val s.val y E → y = x.val := by
  have eq := gh_fixed_local_read Z tr nt rud w X e a s
  constructor
  · rintro ⟨pos,uniq⟩
    obtain ⟨E,es,ep⟩ := (eq x).mp pos
    exact ⟨E,es,ep,fun y yt hy => congrArg Subtype.val (uniq ⟨y,yt⟩
      ((eq ⟨y,yt⟩).mpr ⟨E,es,hy⟩))⟩
  rintro ⟨E,es,ep,uniq⟩
  refine ⟨(eq x).mpr ⟨E,es,ep⟩,fun y hy => ?_⟩
  obtain ⟨D,ds,dp⟩ := (eq y).mp hy
  have same := gh_assignments_unique Z ds es tr
  subst D
  exact Subtype.ext (uniq y.val y.property dp)

end UltimateL.RouteAOriginal.RankMarker
