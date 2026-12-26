import ColumnVpSteerTurn
import ColumnVpCanonicalTrack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The actual degree-steering engine. The prestrategy is a single
internal set-function of L(S,z) on its real carrier d. Any play
against the strategy at a generator y of d lifts to the original
winning strategy's game without changing the degree. Its
continuity is checked by exact finite-prefix equality. -/
theorem steering_canonical_local_family {S w R Q B L H T E σ c z d A0 : M.Domain}
    (real : Baire_d I w R) (base : SteeringBase Z S w Q B L H)
    (space : Fseq_space_d I w w T) (num : Gs_number_d I w T E)
    (cr : M.mem c R) (_zr : M.mem z R) (above : RelLe S c z)
    (decode : Gs_decode_d I w T E c σ) (degree : RelDegree R S z d) (b : Bool)
    (A0s : M.MemberSubset A0 w) (A0turn : ∀n,M.mem n w→(M.mem n A0↔Gm_turn_d I b w n)) :
    ∃ U F V,Seed (M:=M) S z U∧La_d U F∧La_d U V∧M.IsSetFunctionFromTo I F d V∧CanonicalTrackFamily Z w B A0 L H σ T d F∧
      (∀ν,M.mem ν V→M.IsSetFunctionFromTo I ν T w)∧
      (∀y y' ν ν' h n m m',Rd_entry_d y ν F→Rd_entry_d y' ν' F→M.mem n w→
        M.IsSetFunctionFromTo I h n w→TrackPrefixAgree (M:=M) n y y'→Rd_entry_d h m ν→Rd_entry_d h m' ν'→m=m')∧
      ∀y ν,Rd_entry_d y ν F→RelLe S z y→∀x,M.mem x d→Gm_follows_d I b w ν x→
        ∃r u,M.mem r d∧M.mem u R∧RelLe S z r∧TwoTracks (M:=M) B r x u∧Gm_follows_d I b w σ r := by
  obtain ⟨U,seed⟩ := seed_exists Z S z
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,R₀,vw,rd,real₀⟩ := relative_degree_is_inner_reals Z real seed degree
  obtain ⟨w',Q',B',L',H',ww,qq,bb,ll,hh,code,clock⟩ := base.localRead z U seed
  have eqv : v=w' := Subtype.ext (vw.trans ww.symm)
  subst w'
  let c' : N.Domain := ⟨c,(rel_le_seed Z seed).mp above⟩
  have cf := function_down Z W i (show M.IsSetFunctionFromTo I (i.map c') (i.map v) (i.map v) from by
    rw [show i.map v=w from vw]; exact (real.2 c).mp cr)
  obtain ⟨σ',σeq⟩ := strategy_from_real Z W i real₀.1 vw space num cf decode
  obtain ⟨T',tspace⟩ := ZF.fseq_space_exists_l J W real₀.1 v
  have Teq : i.map T'=T := Z.1.eq_of_same_members _ _ fun t=>
    ((finite_natural_space_image Z W i real₀.1 tspace t).trans (vw.symm ▸ space t).symm)
  have sig := function_down Z W i (show M.IsSetFunctionFromTo I (i.map σ') (i.map T') (i.map v) from by
    rw [σeq,Teq,show i.map v=w from vw]; exact decode.1)
  obtain ⟨A,As,turn⟩ := steering_turn_set W v b
  have Aeq : i.map A=A0 := Z.1.eq_of_same_members _ _ fun n=>by
    constructor
    · intro na
      obtain ⟨n',na',rfl⟩ := (i.full A n).mp na
      have nw := As n' na'
      have nwM := i.mem.mpr nw
      rw [show i.map v=w from vw] at nwM
      apply (A0turn (i.map n') nwM).mpr
      have b' := (full_turn_image Z W i real₀.1 nw b).mp ((turn n' nw).mp na')
      rw [show i.map v=w from vw] at b'
      exact b'
    · intro na
      have nw := A0s n na
      obtain ⟨n',nw',rfl⟩ := (i.full v n).mp (show M.mem n (i.map v) from by rw [show i.map v=w from vw]; exact nw)
      have b' := (A0turn (i.map n') nw).mp na
      have b'' : Gm_turn_d I b (i.map v) (i.map n') := by
        rw [show i.map v=w from vw]; exact b'
      exact i.mem.mpr ((turn n' nw').mpr ((full_turn_image Z W i real₀.1 nw' b).mpr b''))
  obtain ⟨F,V,Vspace,Ff,Fr⟩ := track_prestra_function_exists W (J:=A) real₀ clock code tspace sig
  have FM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full Ff
  have eqD : i.map R₀=d := rd
  rw [eqD] at FM
  have family : CanonicalTrackFamily Z w B A0 L H σ T d F.val := by
    refine ⟨FM.1.1,?_⟩
    intro y ν
    constructor
    · intro yν
      have yd := FM.input_mem_of_pairMember yν
      obtain ⟨y₀,y₀R,rfl⟩ := (i.full R₀ y).mp (eqD.symm ▸ yd)
      obtain ⟨ν₀,ν₀V,rfl⟩ := (i.full V ν).mp (FM.output_mem_of_pairMember yν)
      have ent := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP W)) Z.1
      have law := track_prestra_at_image Z W i real₀.1 code clock tspace sig ((real₀.2 y₀).mp y₀R)
        ((Fr y₀ ν₀).mp ((ent ..).mpr yν)).2
      rw [show i.map v=w from vw,show i.map B'=B from bb,Aeq,show i.map L'=L from ll,show i.map H'=H from hh,σeq,Teq] at law
      exact ⟨yd,law⟩
    · rintro ⟨yd,law⟩
      obtain ⟨y₀,y₀R,rfl⟩ := (i.full R₀ y).mp (eqD.symm ▸ yd)
      obtain ⟨ν₀,ν₀V,yν⟩ := Ff.2.2 y₀ y₀R
      have law₀ := track_prestra_at_image Z W i real₀.1 code clock tspace sig ((real₀.2 y₀).mp y₀R)
        ((Fr y₀ ν₀).mp yν).2
      rw [show i.map v=w from vw,show i.map B'=B from bb,Aeq,show i.map L'=L from ll,show i.map H'=H from hh,σeq,Teq] at law₀
      have eq := track_prestra_at_unique Z real.1 base.clock base.code space decode.1
        ((real.2 (i.map y₀)).mp ((degree _).mp yd).1) law₀ law
      exact eq ▸ (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp yν
  refine ⟨U,F.val,V.val,seed,F.property,V.property,FM,family,?_,?_,?_⟩
  · intro ν νV
    obtain ⟨ν',ν'V,rfl⟩ := (i.full V ν).mp νV
    have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full ((Vspace ν').mp ν'V)
    rw [Teq,show i.map v=w from vw] at fn
    exact fn
  · intro y y' ν ν' h n m m' yν y'ν' nw hf agr hm hm'
    obtain ⟨y₀,y₀R,rfl⟩ := (i.full R₀ y).mp (eqD.symm ▸ FM.input_mem_of_pairMember yν)
    obtain ⟨y₁,y₁R,rfl⟩ := (i.full R₀ y').mp (eqD.symm ▸ FM.input_mem_of_pairMember y'ν')
    obtain ⟨ν₀,ν₀V,rfl⟩ := (i.full V ν).mp (FM.output_mem_of_pairMember yν)
    obtain ⟨ν₁,ν₁V,rfl⟩ := (i.full V ν').mp (FM.output_mem_of_pairMember y'ν')
    have ent := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP W)) Z.1
    have l0 := track_prestra_at_image Z W i real₀.1 code clock tspace sig ((real₀.2 y₀).mp y₀R)
      ((Fr y₀ ν₀).mp ((ent ..).mpr yν)).2
    have l1 := track_prestra_at_image Z W i real₀.1 code clock tspace sig ((real₀.2 y₁).mp y₁R)
      ((Fr y₁ ν₁).mp ((ent ..).mpr y'ν')).2
    have codeM := two_track_code_image Z W i code
    have clockM := turns_image Z W i clock
    have y0M := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full ((real₀.2 y₀).mp y₀R)
    have y1M := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full ((real₀.2 y₁).mp y₁R)
    rw [show i.map v=w from vw,show i.map Q'=Q from qq,show i.map B'=B from bb] at codeM
    rw [show i.map v=w from vw,show i.map L'=L from ll,show i.map H'=H from hh] at clockM
    rw [show i.map v=w from vw,show i.map B'=B from bb,Aeq,show i.map L'=L from ll,show i.map H'=H from hh,σeq,Teq] at l0 l1
    rw [show i.map v=w from vw] at y0M y1M
    exact track_prestra_at_continuous Z real.1 clockM codeM space decode.1 y0M y1M nw hf agr l0 l1 hm hm'
  · intro y ν yν zy x xd follows
    obtain ⟨y₀,y₀R,rfl⟩ := (i.full R₀ y).mp (eqD.symm ▸ FM.input_mem_of_pairMember yν)
    obtain ⟨ν₀,ν₀V,rfl⟩ := (i.full V ν).mp (FM.output_mem_of_pairMember yν)
    obtain ⟨x₀,x₀R,rfl⟩ := (i.full R₀ x).mp (eqD.symm ▸ xd)
    have ent := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP W)) Z.1
    obtain ⟨u,uf,lr,hr,nf,law⟩ := ((Fr y₀ ν₀).mp ((ent ..).mpr yν)).2
    have fol : Gm_follows_d I b (i.map v) (i.map ν₀) (i.map x₀) := by
      rw [show i.map v=w from vw]
      exact follows
    have fol₀ := follows_pull Z W i real₀.1 ((real₀.2 x₀).mp x₀R) fol
    obtain ⟨r,rf,lift⟩ := two_track_lift_exists W real₀.1 code tspace sig ((real₀.2 x₀).mp x₀R) (fn0_function_l (ZF.modelsKP W) uf)
    have follow₀ := track_lift_follows W real₀.1 code tspace sig (fn0_function_l (ZF.modelsKP W) uf)
      ((real₀.2 x₀).mp x₀R) rf (fn0_function_l (ZF.modelsKP W) nf) turn law lift fol₀
    obtain ⟨u₂,u₂f,tracks,opp⟩ := track_lift_split W real₀.1 code tspace sig
      (fn0_function_l (ZF.modelsKP W) uf) ((real₀.2 x₀).mp x₀R) rf turn lift
    have rM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full rf
    have xM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full ((real₀.2 x₀).mp x₀R)
    have yM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full ((real₀.2 y₀).mp y₀R)
    have uM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) i.map i.inj i.full u₂f
    rw [show i.map v=w from vw] at rM xM yM uM
    have globalTracks := two_tracks_image Z W i code rf ((real₀.2 x₀).mp x₀R) u₂f tracks
    rw [show i.map B'=B from bb] at globalTracks
    have split := relative_track_split Z base rM xM uM globalTracks
    have recover : RelLe S y₀.val u₂.val := by
      obtain ⟨T₂,seed₂⟩ := seed_exists Z S u₂.val
      obtain ⟨w₂,Q₂,B₂,L₂,H₂,ww₂,qq₂,bb₂,ll₂,hh₂,_,_⟩ := base.localRead u₂.val T₂ seed₂
      cases b with
      | true =>
        have re₀ : Re_d J H' u₂ y₀ := restrict_by (Z:=W) clock.right.1 u₂f ((real₀.2 y₀).mp y₀R)
          (fun i n a in' ia=>by
            obtain ⟨j,ij,ja⟩ := (hr.2 i a).mp ia
            obtain rfl := clock.right.1.1.2 i n j in' ij
            exact opp n (clock.right.1.output_mem_of_pairMember in') (clock.odd i n in') a ja)
        have reM := re_image Z W i clock.right.1 u₂f re₀
        rw [show i.map H'=H from hh] at reM
        exact rel_le_reindex Z real.1 uM base.clock.right.1 reM ((rel_le_seed Z seed₂).mpr (hh₂ ▸ H₂.property))
      | false =>
        have re₀ : Re_d J L' u₂ y₀ := restrict_by (Z:=W) clock.left.1 u₂f ((real₀.2 y₀).mp y₀R)
          (fun i n a in' ia=>by
            obtain ⟨j,ij,ja⟩ := (lr.2 i a).mp ia
            obtain rfl := clock.left.1.1.2 i n j in' ij
            exact opp n (clock.left.1.output_mem_of_pairMember in') (clock.even i n in') a ja)
        have reM := re_image Z W i clock.left.1 u₂f re₀
        rw [show i.map L'=L from ll] at reM
        exact rel_le_reindex Z real.1 uM base.clock.left.1 reM ((rel_le_seed Z seed₂).mpr (ll₂ ▸ L₂.property))
    have rz := (rel_le_seed Z seed).mpr r.property
    have rd' := (degree r.val).mpr ⟨(real.2 r.val).mpr rM,rz⟩
    have followM := follows_image Z W i real₀.1 rf follow₀
    rw [show i.map v=w from vw,σeq] at followM
    exact ⟨r.val,u₂.val,rd',(real.2 u₂.val).mpr uM,rel_le_trans Z zy (rel_le_trans Z recover split.2),globalTracks,followM⟩

#print axioms steering_canonical_local_family
end UltimateL.RouteCol
